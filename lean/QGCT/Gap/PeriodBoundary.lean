module

public import QGCT.Gap.PeriodNorm

/-!
# Stepping to a new tight constraint

In a finite family of nonnegative slacks, take the smallest
positive ratio along a direction that decreases at least one
slack and leaves the existing zeros unchanged.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem boundary (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, x i = 0 → v i = 0)
    (hp : ∃ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ x i - t*v i) ∧ ∃ i, 0 < x i ∧ x i - t*v i = 0 := by
  let s := univ.filter (fun i => 0 < v i)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun i => x i/v i) hs
  have hv := (mem_filter.mp hi).2
  have ht : 0 < x i := lt_of_le_of_ne (hx i) (fun h => hv.ne' (hz i h.symm))
  have hq := div_pos ht hv
  refine ⟨_,hq,?_,i,ht,by rw [div_mul_cancel₀ _ hv.ne',sub_self]⟩
  intro j
  refine sub_nonneg.mpr ?_
  rcases le_or_gt (v j) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hq.le h).trans (hx j)
  exact (le_div_iff₀ h).mp (hm j (mem_filter.mpr ⟨mem_univ _,h⟩))

end QGCT.Gap.Cover.Determinants
