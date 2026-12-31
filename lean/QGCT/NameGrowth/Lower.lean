module

public import QGCT.NameGrowth.Base
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting distinct names of prescribed total cost

The antidiagonal indexes all possible excess lengths. For each length
profile we count tuples, subtract the tuples with collisions, and then
project injective tuples to their unordered sets of occurring names.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Function
open scoped Classical

namespace QGCT.NameGrowth

variable {m n g r c L : ℕ}

namespace Ordered

/-- Coordinate i carries a leading one followed by g + x i arbitrary bits. -/
def box (g : ℕ) (x : Fin n →₀ ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => Ico (2^(g+x i)) (2^(g+x i+1))

variable {x : Fin n →₀ ℕ} {u : Fin n → ℕ}

lemma size_in_box (h : u ∈ box g x) (i : Fin n) :
    (u i).size = g+x i+1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp h i)
  exact le_antisymm (Nat.size_le.mpr hu) (Nat.lt_size.mpr hl)

lemma box_card (hx : ∑ i, x i = r) :
    (box g x).card = 2^(g*n+r) := by
  rw [box,Fintype.card_piFinset]
  have he (i : Fin n) : (Ico (2^(g+x i)) (2^(g+x i+1))).card = 2^(g+x i) := by
    rw [Nat.card_Ico,pow_succ]
    omega
  simp only [he]
  rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    hx,Nat.mul_comm n g]

/-- An ordered pair of distinct coordinates with the same name. -/
def clash (g : ℕ) (x : Fin n →₀ ℕ) (ij : Fin n × Fin n) :=
  (box g x).filter fun u => ij.1 ≠ ij.2 ∧ u ij.1 = u ij.2

/-- The second coordinate preserves the original value when we
overwrite the first by an arbitrary payload of g bits. -/
lemma clash_card (g : ℕ) (x : Fin n →₀ ℕ) (ij : Fin n × Fin n) :
    (clash g x ij).card * 2^g ≤ (box g x).card := by
  let write (p : (Fin n → ℕ) × ℕ) := update p.1 ij.1 (2^(g+x ij.1) + p.2)
  have ht : Set.MapsTo write (↑(clash g x ij ×ˢ range (2^g)) : Set ((Fin n → ℕ) × ℕ))
      ↑(box g x) := by
    rintro ⟨u,t⟩ h
    obtain ⟨hu,hh⟩ := mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases he : i = ij.1
    · subst i
      simp only [write,update_self,mem_Ico,pow_succ]
      have hp := mem_range.mp hh
      have hm : 2^g ≤ 2^(g+x ij.1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      omega
    simp only [write,update_of_ne he]
    exact Fintype.mem_piFinset.mp (mem_filter.mp hu).1 _
  have hi : Set.InjOn write (↑(clash g x ij ×ˢ range (2^g)) : Set ((Fin n → ℕ) × ℕ)) := by
    rintro ⟨u,t⟩ hu ⟨v,s⟩ hv h
    obtain ⟨hne,he⟩ := (mem_filter.mp (mem_product.mp hu).1).2
    have hf := (mem_filter.mp (mem_product.mp hv).1).2.2
    have h' (i : Fin n) (hne : i ≠ ij.1) : u i = v i := by
      simpa only [write,update_of_ne hne] using congrFun h i
    apply Prod.ext
    · funext i
      by_cases hh : i = ij.1
      · subst i
        exact he.trans ((h' _ hne.symm).trans hf.symm)
      exact h' _ hh
    simpa only [write,update_self,Nat.add_right_inj] using congrFun h ij.1
  simpa only [card_product,card_range] using card_le_card_of_injOn write ht hi


def good (g : ℕ) (x : Fin n →₀ ℕ) := (box g x).filter Injective

lemma at_least_half (hg : 2*n^2 ≤ 2^g) (x : Fin n →₀ ℕ) :
    (box g x).card ≤ 2*(good g x).card := by
  let bad := (box g x).filter fun u => ¬ Injective u
  have hbad : bad ⊆ univ.biUnion (clash g x) := by
    intro u hu
    obtain ⟨h,hn⟩ := mem_filter.mp hu
    unfold Injective at hn
    push Not at hn
    obtain ⟨i,j,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨h,hne,he⟩⟩
  have hm : bad.card * 2^g ≤ n^2*(box g x).card := by
    calc
      _ ≤ (∑ ij, (clash g x ij).card) * 2^g :=
        Nat.mul_le_mul_right _ ((card_le_card hbad).trans card_biUnion_le)
      _ = ∑ ij, (clash g x ij).card * 2^g := sum_mul _ _ _
      _ ≤ ∑ _ij : Fin n × Fin n, (box g x).card := sum_le_sum fun ij _ => clash_card _ _ _
      _ = _ := by simp [Fintype.card_prod,sq]
  have he : 2*bad.card ≤ (box g x).card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^g)
    calc
      _ = 2*(bad.card * 2^g) := Nat.mul_assoc _ _ _
      _ ≤ 2*(n^2*(box g x).card) := Nat.mul_le_mul_left _ hm
      _ = 2*n^2*(box g x).card := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2^g*(box g x).card := Nat.mul_le_mul_right _ hg
      _ = _ := Nat.mul_comm _ _
  have ha : (good g x).card + bad.card = (box g x).card :=
    card_filter_add_card_filter_not _
  omega


def choices (m g r : ℕ) : Finset (Fin (m+1) → ℕ) :=
  ((univ : Finset (Fin (m+1))).finsuppAntidiag r).biUnion (good g)

lemma choices_card (hg : 2*(m+1)^2 ≤ 2^g) (r : ℕ) :
    (r+m).choose m * 2^(g*(m+1)+r) ≤ 2*(choices m g r).card := by
  let A := (univ : Finset (Fin (m+1))).finsuppAntidiag r
  have he : A.card = (r+m).choose m := by
    unfold A
    rw [card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
      show m+1+r-1=r+m by omega,Nat.choose_symm_add]
  have hd : (↑A : Set (Fin (m+1) →₀ ℕ)).PairwiseDisjoint (good g) := by
    intro x _ y _ hne
    refine disjoint_left.mpr ?_
    intro u hu hv
    apply hne
    ext i
    have h₁ := size_in_box (mem_filter.mp hu).1 i
    have h₂ := size_in_box (mem_filter.mp hv).1 i
    omega
  rw [← he,choices,card_biUnion hd,mul_sum]
  calc
    _ = ∑ _x ∈ A, 2^(g*(m+1)+r) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      rw [← box_card (g:=g) (mem_finsuppAntidiag.mp hx).1]
      exact at_least_half hg x

def forget (u : Fin n → ℕ) : Finset ℕ := univ.image u

lemma injective_of_choice {u : Fin (m+1) → ℕ} (hu : u ∈ choices m g r) : Injective u := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hu
  exact (mem_filter.mp h).2

lemma choice_cost {u : Fin (m+1) → ℕ} (hu : u ∈ choices m g r) (c : ℕ) :
    cost c (forget u) = 8*((g+1)*(m+1)+r)+c*(m+1) := by
  have hi := injective_of_choice hu
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hu
  have hh := (mem_finsuppAntidiag.mp hx).1
  have hv (i : Fin (m+1)) : (u i).size = g+1+x i := by
    rw [size_in_box (mem_filter.mp h).1]
    omega
  rw [cost,forget,sum_image hi.injOn]
  simp only [hv,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,hh]
  ring


lemma fiber_card {S : Finset ℕ} (hS : S ∈ (choices m g r).image forget) :
    ((choices m g r).filter fun u => forget u = S).card ≤ (m+1).factorial := by
  have hc : S.card = m+1 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hS
    rw [forget,card_image_of_injective _ (injective_of_choice hu),card_univ,Fintype.card_fin]
  let T := (choices m g r).filter fun u => forget u = S
  have hm (u : T) (i : Fin (m+1)) : u.val i ∈ S := by
    rw [← (mem_filter.mp u.property).2]
    exact mem_image_of_mem _ (mem_univ _)
  let e (u : T) : Fin (m+1) ↪ S :=
    ⟨fun i => ⟨u.val i,hm u i⟩,fun _ _ h => injective_of_choice
      (mem_filter.mp u.property).1 (congrArg Subtype.val h)⟩
  have hi : Injective e := by
    intro u v h
    apply Subtype.ext
    funext i
    exact congrArg (fun f : Fin (m+1) ↪ S => (f i).val) h
  have hh := Fintype.card_le_of_injective e hi
  rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_coe,hc,Fintype.card_fin,
    Nat.descFactorial_self] at hh
  exact hh

lemma forget_bound (g r : ℕ) (hl : 8*((g+1)*(m+1)+r)+c*(m+1) ≤ L) :
    (choices m g r).card ≤ (m+1).factorial * number c L := by
  have hs : (choices m g r).image forget ⊆ family c L := by
    intro S hS
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hS
    rw [mem_family,choice_cost hu]
    exact hl
  exact (card_le_mul_card_image _ _ (fun _ h => fiber_card h)).trans
    (Nat.mul_le_mul_left _ (card_le_card hs))


end Ordered

/-- Choose a weak composition of r, then fill each name with a
leading one and the specified number of payload bits. The size
hypothesis bounds the loss from collisions by a factor of two.
Forgetting the order costs at most the factorial of the list length. -/
theorem lower {m g r c L : ℕ} (hg : 2*(m+1)^2 ≤ 2^g)
    (hl : 8*((g+1)*(m+1)+r)+c*(m+1) ≤ L) :
    (r+m).choose m * 2^(g*(m+1)+r) ≤ 2 * (m+1).factorial * number c L := by
  rw [mul_assoc 2]
  exact (Ordered.choices_card hg r).trans (Nat.mul_le_mul_left 2 (Ordered.forget_bound g r hl))

end QGCT.NameGrowth
