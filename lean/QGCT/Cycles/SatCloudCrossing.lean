module

public import QGCT.Cycles.SatCloudSign

/-!
# A single direction witnesses many color collisions

Join pairs of Boolean vertices by changing coordinates in a fixed order.
At the first change of color the hybrid pair records the original pair
injectively. This estimate costs just one factor of the dimension.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

def splice (a : ℕ) (x y : BitString d) : BitString d :=
  fun i => if i.val < a then y i else x i

def turn (a : ℕ) (z : BitString d × BitString d) :=
  (splice a z.1 z.2,splice a z.2 z.1)

theorem undo (a : ℕ) (x y : BitString d) :
    turn a (splice a x y,splice a y x) = (x,y) := by
  apply Prod.ext <;> funext i <;> by_cases h : i.val < a <;> simp [turn,splice,h]

theorem splice_next (x y : BitString d) (j : Fin d) :
    splice (j.val+1) x y = splice j.val x y ∨
      splice (j.val+1) x y = flip j (splice j.val x y) := by
  by_cases h : x j = y j
  · left
    funext i
    by_cases he : i = j
    · subst i
      simp [splice,h]
    have hi : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp only [splice,hi]
  right
  funext i
  by_cases he : i = j
  · subst i
    simp [splice,flip,Bool.eq_not_of_ne (Ne.symm h)]
  have hi : i.val < j.val+1 ↔ i.val < j.val := by omega
  simp only [splice,flip,he,hi,ite_false]

def side (v : BitString d → Bool) (b : Bool) := univ.filter fun u => v u = b

def crossing (v : BitString d → Bool) (j : Fin d) :=
  univ.filter fun u => v (flip j u) ≠ v u

theorem interrupted {v : BitString d → Bool} {x y : BitString d} (h : v x ≠ v y) :
    ∃ j : Fin d, splice j.val x y ∈ crossing v j := by
  by_contra! hn
  have he (a : ℕ) (ha : a ≤ d) : v (splice a x y) = v x := by
    induction a with
    | zero => exact congrArg v (funext (fun i => ite_eq_right (Nat.not_lt_zero i.val)))
    | succ a ih =>
      let j : Fin d := ⟨a,ha⟩
      rw [← ih (by omega)]
      rcases splice_next x y j with hi|hi
      · exact congrArg v hi
      have hh : v (flip j (splice j.val x y)) = v (splice j.val x y) :=
        Classical.byContradiction fun hu => hn j (mem_filter.mpr ⟨mem_univ _,hu⟩)
      exact (congrArg v hi).trans hh
  have hs : splice d x y = y := funext fun i => ite_eq_left i.isLt
  exact h ((he d le_rfl).symm.trans (congrArg v hs))

theorem crossing_bound (v : BitString d → Bool) (M : ℕ)
    (h : ∀ j, (crossing v j).card ≤ M) :
    (side v true).card * (side v false).card ≤ d * (M * 2^d) := by
  let P := fun j : Fin d => ((crossing v j) ×ˢ univ).image (turn j.val)
  have he : (side v true) ×ˢ (side v false) ⊆ univ.biUnion P := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hn : v x ≠ v y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    obtain ⟨j,hj⟩ := interrupted hn
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr
      ⟨_,mem_product.mpr ⟨hj,mem_univ _⟩,undo j.val x y⟩⟩
  rw [← card_product]
  calc
    _ ≤ (univ.biUnion P).card := card_le_card he
    _ ≤ ∑ j, (P j).card := card_biUnion_le
    _ ≤ ∑ _j : Fin d, M * 2^d := sum_le_sum (fun j _ =>
      card_image_le.trans (by
        rw [card_product,card_univ,show Fintype.card (BitString d) = 2^d by simp [BitString]]
        exact Nat.mul_le_mul_right _ (h j)))
    _ = _ := by simp


theorem side_total (v : BitString d → Bool) :
    (side v true).card + (side v false).card = 2^d := by
  simpa only [side,Bool.not_eq_true,card_univ,BitString,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] using
    card_filter_add_card_filter_not (s := univ) (fun u => v u = true)

theorem large_crossing (v : BitString d → Bool) {M : ℕ}
    (h : ∀ b, 2*d*M < (side v b).card) :
    ∃ j, M < (crossing v j).card := by
  by_contra! hn
  have hb := crossing_bound v M hn
  rw [← side_total v] at hb
  have hp := Nat.mul_lt_mul_of_pos_right (h true)
    ((Nat.zero_le _).trans_lt (h false))
  have hq := Nat.mul_lt_mul_of_pos_right (h false)
    ((Nat.zero_le _).trans_lt (h true))
  nlinarith only [hb,hp,hq]

def discrepancy (v : BitString d → Bool) (u : BitString d) := v u ^^ bitParity u

theorem sign_side (v : BitString d → Bool) (b : Bool) :
    side (discrepancy v) b = mistakes v (!b) := by
  ext u
  simp only [side,mistakes,mem_filter,mem_univ,true_and]
  unfold discrepancy
  cases v u <;> cases bitParity u <;> cases b <;> simp

theorem edge_cross (v : BitString d → Bool) (j : Fin d) (u : BitString d) :
    u ∈ crossing (discrepancy v) j ↔ v (flip j u) = v u := by
  simp only [crossing,mem_filter,mem_univ,true_and,discrepancy,parity_flip]
  cases v u <;> cases v (flip j u) <;> cases bitParity u <;> decide

def matched (v : BitString d → Bool) (j : Fin d) (b : Bool) :=
  (positiveClass v b).filter fun u => v (flip j u) = v u

theorem crossing_cover (v : BitString d → Bool) (j : Fin d) :
    (crossing (discrepancy v) j).card ≤
      2*((matched v j true).card+(matched v j false).card) := by
  let S := matched v j true ∪ matched v j false
  have he (u) (ho : bitParity u = true) (hu : v (flip j u) = v u) : u ∈ S := by
    have hm : u ∈ matched v j (v u) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ho⟩,rfl⟩,hu⟩
    cases h : v u
    · rw [h] at hm
      exact mem_union_right _ hm
    rw [h] at hm
    exact mem_union_left _ hm
  have hs : crossing (discrepancy v) j ⊆ S ∪ S.image (flip j) := by
    intro u ho
    have hu := (edge_cross v j u).mp ho
    by_cases ht : bitParity u = true
    · exact mem_union_left _ (he _ ht hu)
    exact mem_union_right _ (mem_image.mpr ⟨flip j u,he _
      (by simp [parity_flip,ht]) (by rw [flip_twice _ _];exact hu.symm),flip_twice _ _⟩)
  have h₁ := (card_le_card hs).trans (card_union_le ..)
  have h₂ : (S.image (flip j)).card ≤ S.card := card_image_le
  have h₃ : S.card ≤ (matched v j true).card + (matched v j false).card := card_union_le ..
  omega

theorem common_direction {F : BitString d → Word} {M : ℕ} (hF : Layout F)
    (hl : ∀ u, (F u).length = n) (h : Threshold f n k)
    (hd : k+2*r < d) (hm : 8*d*M < (ball d r).card) :
    ∃ j b, M < (matched (f ∘ F) j b).card := by
  have he (b) : 2*d*(4*M) < (side (discrepancy (f ∘ F)) b).card := by
    rw [sign_side,show 2*d*(4*M)=8*d*M by ring]
    exact hm.trans_le (mistake_bound hF hl h hd _)
  obtain ⟨j,hj⟩ := large_crossing _ he
  have hh := hj.trans_le (crossing_cover _ _)
  by_contra! hn
  have := hn j true
  have := hn j false
  omega

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
