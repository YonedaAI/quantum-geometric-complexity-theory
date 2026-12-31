module

public import QGCT.Quantum.SparseCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary internal edge bound on binary labels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {I : Type} [Fintype I] {x y z : I → Bool} {i j : I}
    {F G : Finset (I → Bool)} {h : ℕ}

open scoped Classical

def flip (x : I → Bool) (i : I) : I → Bool := Function.update x i (!x i)

omit [Fintype I] in
@[simp] lemma flip_self (x : I → Bool) (i : I) : flip x i i = !x i := by simp [flip]

omit [Fintype I] in
lemma flip_other (x : I → Bool) (h : j ≠ i) : flip x i j = x j :=
  Function.update_of_ne h _ _

omit [Fintype I] in
@[simp] lemma flip_flip (x : I → Bool) (i : I) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  rw [flip_other _ h,flip_other _ h]

def adjacent (F : Finset (I → Bool)) (x : I → Bool) :=
  univ.filter fun i => flip x i ∈ F

def edges (F : Finset (I → Bool)) := ∑ x ∈ F, (adjacent F x).card

def fromSide (F G : Finset (I → Bool)) (i : I) := F.filter fun x => flip x i ∈ G

lemma side_card (F G : Finset (I → Bool)) (i : I) :
    (fromSide F G i).card ≤ min F.card G.card := by
  refine le_min (card_le_card (filter_subset _ _)) ?_
  exact card_le_card_of_injOn (fun x => flip x i) (fun _ h => (mem_filter.mp h).2)
    ((show Function.Involutive (fun x : I → Bool => flip x i) from fun x => flip_flip x i).injective.injOn)

lemma cross (hc : ∀ x ∈ F, ∀ y ∈ G, x i ≠ y i) :
    (∑ x ∈ F, (adjacent (F ∪ G) x).card) ≤ edges F + (fromSide F G i).card := by
  rw [fromSide,card_filter,edges,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hs : adjacent (F ∪ G) x ⊆ adjacent F x ∪
      (if flip x i ∈ G then {i} else ∅) := by
    intro j hj
    rcases mem_union.mp (mem_filter.mp hj).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have he : i = j := by
      by_contra hn
      exact hc x hx _ h (flip_other _ hn).symm
    subst j
    exact mem_union_right _ (by simp [h])
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by split <;> simp))

lemma divide (hc : ∀ x ∈ F, ∀ y ∈ G, x i ≠ y i) :
    edges (F ∪ G) ≤ edges F + edges G + 2*min F.card G.card := by
  have hd : Disjoint F G := disjoint_left.mpr fun _ h e => hc _ h _ e rfl
  have hc' := cross (F:=G) (G:=F) (i:=i) (fun _ h _ h' => (hc _ h' _ h).symm)
  rw [union_comm] at hc'
  rw [edges,sum_union hd]
  have := cross hc
  have := side_card F G i
  have := side_card G F i
  omega

private lemma growth_aux {a b : ℕ} (h : b ≤ a) :
    a^a * b^b * 2^(2*b) ≤ (a+b)^(a+b) := by
  have ht : a*b*2^2 ≤ (a+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left ht b)
    (Nat.pow_le_pow_left (Nat.le_add_right a b) (a-b))
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_add,show 2*b+(a-b)=a+b by omega] at hh
  convert hh using 1
  conv_lhs => lhs;lhs;rhs;rw [show a=b+(a-b) by omega]
  rw [pow_add]
  ring

lemma growth (a b : ℕ) : a^a * b^b * 2^(2*min a b) ≤ (a+b)^(a+b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,mul_comm (a^a),add_comm a b]
    exact growth_aux h
  rw [min_eq_right h]
  exact growth_aux h

end QGCT.Quantum.Echo
