module

public import QGCT.NameGrowth.Observable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal observations in a finite family of real inner product spaces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical RealInnerProductSpace

namespace QGCT.NameGrowth

variable {I J K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Fintype K]
  {E : K → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]

/-- Each column tests only the space of its color. The squared
norm budget for a row is the sum over colors, independently of
how many columns use each color. -/
theorem colored_bound (z : J → I → ℝ) (color : I → K)
    (u : ∀ i, E (color i)) (v : J → ∀ k, E k)
    {b : ℝ} {d : K → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (hu : ∀ i, ‖u i‖^2 ≤ 1) (hv : ∀ j k, ‖v j k‖^2 ≤ d k) (hb : 0 ≤ b)
    (h : b * Fintype.card I * Fintype.card J ≤
      ∑ j, ∑ i, z j i * ⟪u i, v j (color i)⟫) :
    b^2 * Fintype.card I ≤ ∑ k, d k := by
  let U (i : I) : PiLp 2 E := PiLp.single 2 (color i) (u i)
  let V (j : J) : PiLp 2 E := WithLp.toLp 2 (v j)
  have he (i : I) (j : J) : ⟪U i, V j⟫ = ⟪u i, v j (color i)⟫ := by
    rw [PiLp.inner_apply,Fintype.sum_eq_single (color i)]
    · simp only [U,V,PiLp.single_eq_same]
    intro k hk
    simp only [U,PiLp.single_eq_of_ne _ hk,inner_zero_left]
  refine observable_bound z U V (sum_nonneg fun k _ => hd k) hz ?_ ?_ hb ?_
  · intro i
    simpa only [U,PiLp.norm_single] using hu i
  · intro j
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun k _ => hv j k
  simpa only [he] using h

end QGCT.NameGrowth
