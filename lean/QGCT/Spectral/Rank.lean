module

public import QGCT.Spectral.Compression

/-!
# Sharp finite rank from positive spectral weights
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped Classical

namespace QGCT.Spectral


variable {a : ℕ → ℝ} {M d r : ℕ}

theorem Data.visible_det (h : Data mass a) (hr : r ≤ (visible a M).card) :
    (table a M r).det ≠ 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (visible a M) by simpa using hr)
  let z := fun i => (f i).val
  have hz : Function.Injective z := Subtype.val_injective.comp f.injective
  have hp (i : Fin r) : ∃ j, a j = z i ∧ 0 < cut M j := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (f i).property
    exact ⟨j,he,by simpa [cut,mem_range.mp hj] using mass_pos j⟩
  have hd := ((h.truncate M).positive hz hp).det_pos
  rw [table,← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hd.ne'

theorem leading (h : r ≤ d) :
    (table a M d).submatrix (Fin.castLE h) (Fin.castLE h) = table a M r := rfl

theorem Data.rank_lower_bound (h : Data mass a) (hd : r ≤ d) (hr : r ≤ (visible a M).card) :
    r ≤ (table a M d).rank := by
  have hs := (table a M d).rank_submatrix_le_of_finite_width (Fin.castLE hd) (Fin.castLE hd)
  rwa [leading,rank_of_det_ne_zero (h.visible_det hr),Fintype.card_fin] at hs

theorem Data.rank_eq (h : Data mass a) (M d : ℕ) :
    (table a M d).rank = min d (visible a M).card := by
  apply le_antisymm
  · exact le_min ((rank_le_card_width _).trans_eq (Fintype.card_fin _)) (rank_cap _ _ _)
  exact h.rank_lower_bound (min_le_left _ _) (min_le_right _ _)

end QGCT.Spectral
