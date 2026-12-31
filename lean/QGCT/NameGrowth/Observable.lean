module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mean correlation with a finite orthogonal ensemble in a real inner product space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical RealInnerProductSpace

namespace QGCT.NameGrowth

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality of the columns removes every off-diagonal
term in the total squared norm of the row combinations. -/
theorem observable_energy (z : J → I → ℝ) (u : I → E)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0) :
    ∑ j, ‖∑ i, z j i • u i‖^2 = (Fintype.card J : ℝ) * ∑ i, ‖u i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp [← sum_mul,hz]

/-- A lower bound on the total signed correlation alone suffices.
No individual row or entry is required to have a positive bias. -/
theorem observable_bound [Nonempty J] (z : J → I → ℝ) (u : I → E) (v : J → E)
    {b d : ℝ} (hd : 0 ≤ d)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (hu : ∀ i, ‖u i‖^2 ≤ 1) (hv : ∀ j, ‖v j‖^2 ≤ d) (hb : 0 ≤ b)
    (h : b * Fintype.card I * Fintype.card J ≤ ∑ j, ∑ i, z j i * ⟪u i, v j⟫) :
    b^2 * Fintype.card I ≤ d := by
  rcases isEmpty_or_nonempty I with hI|hI
  · simpa using hd
  let w (j : J) := ∑ i, z j i • u i
  have hw : ∑ j, ‖w j‖^2 ≤ (Fintype.card J : ℝ) * Fintype.card I := by
    rw [show (∑ j, ‖w j‖^2) = _ from observable_energy z u hz]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using sum_le_sum (s:=univ) (fun i _ => hu i)
  have ht : ∑ j, ‖v j‖^2 ≤ (Fintype.card J : ℝ) * d := by
    simpa using sum_le_sum (s:=univ) (fun j _ => hv j)
  have he : b * Fintype.card I * Fintype.card J ≤ ∑ j, ‖w j‖ * ‖v j‖ := by
    refine h.trans (sum_le_sum fun j _ => ?_)
    have hh := norm_inner_le_norm (𝕜:=ℝ) (w j) (v j)
    rw [Real.norm_eq_abs] at hh
    simpa only [w,sum_inner,real_inner_smul_left] using (le_abs_self _).trans hh
  have hi : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hj : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ (mul_pos hi (pow_pos hj 2))
  calc
    _ = (b * Fintype.card I * Fintype.card J)^2 := by ring
    _ ≤ (∑ j, ‖w j‖ * ‖v j‖)^2 := pow_le_pow_left₀ (by positivity) he _
    _ ≤ (∑ j, ‖w j‖^2) * ∑ j, ‖v j‖^2 :=
      sum_mul_sq_le_sq_mul_sq univ (fun j => ‖w j‖) (fun j => ‖v j‖)
    _ ≤ ((Fintype.card J : ℝ) * Fintype.card I) * (Fintype.card J * d) :=
      mul_le_mul hw ht (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end QGCT.NameGrowth
