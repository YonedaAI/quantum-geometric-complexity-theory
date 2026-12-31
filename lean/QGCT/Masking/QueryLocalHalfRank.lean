module

public import QGCT.Masking.QueryLocalHalf

/-!
# The rank detected on a single half and its feature cost

At each order t the passage from n to n−1 variables in address
space costs at most 2t logarithmic bits. A mask on the larger cube
is specified by its projection and two subsets of the projection.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical ComplexOrder

namespace Coherent.PlaceGram

open Witness Fingerprint Leading
open Noise (push rest rest_push rest_shift push_rest)

variable {n q t s c : ℕ} {D : Data (n+1) q}

theorem half_rank (h : Realizes (@translates (n+1)) c D) (hc : 0 < c)
    (ht : t ≤ q) (hs : Sparse (n+1) s t) :
    #(masks n t) ≤ (Witness.gram D (Table.circuits (n+1) s)).rank := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let i : masks n t → masks (n+1) q := fun S =>
    ⟨S.val.image (push false),mem_filter.mpr ⟨mem_univ _,
      card_image_le.trans ((mem_filter.mp S.property).2.trans ht)⟩⟩
  let g : indicators n t × BitString n → Table.circuits (n+1) s × (Fin (j+1) → BitString (n+1)) :=
    fun fa => (⟨half fa.1.val,half_small hs fa.1.property⟩,
      Fin.cons (push false fa.2) (fun _ => push true fa.2))
  have he : features (indicators n t) t =
      (columns translates (j+1) q (Table.circuits (n+1) s)).submatrix i g := by
    ext S fa
    simp only [features,columns,Matrix.of_apply,Matrix.submatrix_apply,column,g,i]
    rw [Fin.prod_univ_succ]
    simp [other_character,half_character]
  rw [← indicators_full n t,he,h.rank]
  exact Matrix.rank_submatrix_le _ _ _
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne (Matrix.eRank_le_card_width _))

def pairs (U : Finset (BitString n)) : Finset (Finset (BitString (n+1))) :=
  (U.powerset ×ˢ U.powerset).image fun p =>
    p.1.image (push false) ∪ p.2.image (push true)

theorem mem_pairs (S : Finset (BitString (n+1))) : S ∈ pairs (S.image rest) := by
  let A := fun b => (S.filter (fun x => x 0 = b)).image rest
  have hs (b) : A b ⊆ S.image rest := image_subset_image (filter_subset ..)
  refine mem_image.mpr ⟨(A false,A true),mem_product.mpr
    ⟨mem_powerset.mpr (hs _),mem_powerset.mpr (hs _)⟩,?_⟩
  have hh (b) : (A b).image (push b) = S.filter (fun x => x 0 = b) := by
    rw [show (A b).image (push b) = _ from image_image]
    refine Eq.trans ?_ image_id
    apply image_congr
    intro x hx
    rw [Function.comp_apply,← (mem_filter.mp hx).2,push_rest]
    rfl
  dsimp only
  rw [hh,hh]
  ext x
  cases h : x 0 <;> simp [h]

theorem mask_half (n t : ℕ) : #(masks (n+1) t) ≤ 2^(2*t) * #(masks n t) := by
  have hh : masks (n+1) t ⊆ (masks n t).biUnion pairs := by
    intro S hS
    exact mem_biUnion.mpr ⟨S.image rest,mem_filter.mpr
      ⟨mem_univ _,card_image_le.trans (mem_filter.mp hS).2⟩,mem_pairs S⟩
  apply ((card_le_card hh).trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ masks n t, 2^(2*t) := by
      apply sum_le_sum
      intro U hU
      apply card_image_le.trans
      rw [card_product,card_powerset,← pow_add,two_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add (mem_filter.mp hU).2 (mem_filter.mp hU).2)
    _ = _ := by simp [mul_comm]

end Coherent.PlaceGram

end QGCT.Masking
