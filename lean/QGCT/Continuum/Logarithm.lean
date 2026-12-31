module

public import QGCT.Continuum.Ideals
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# An explicit qubit logarithm away from the antipode
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

local instance : NormedAlgebra ℚ Spin := NormedAlgebra.restrictScalars ℚ ℝ Spin

def logStep (A : Spin) := (Real.sinc (angle A))⁻¹ • (A - half A • (1:Spin))

theorem exp_axis (z : ℂ) : exp (axis z) = axis (Complex.exp z) := by
  have he : axis z = Matrix.diagonal ![z,conj z] := by
    simp [Matrix.diagonal_fin_two,axis,frame]
  rw [he,Matrix.exp_diagonal,Pi.exp_def,Matrix.diagonal_fin_two]
  simp [axis,frame,← Complex.exp_eq_exp_ℂ,Complex.exp_conj]

theorem log_axis {θ : ℝ} (hl : 0 ≤ θ) (hu : θ < Real.pi) :
    logStep (axis (Complex.exp (θ*Complex.I))) = axis (θ * Complex.I) := by
  have hs := Real.sinc_pos (show |θ| < Real.pi by rwa [abs_of_nonneg hl])
  have hx : (Real.sinc θ)⁻¹ * Real.sin θ = θ := by
    by_cases hz : θ = 0
    · simp [hz]
    have he : Real.sin θ = Real.sinc θ * θ := by
      rw [Real.sinc_of_ne_zero hz,div_mul_cancel₀ _ hz]
    rw [he,inv_mul_cancel_left₀ hs.ne']
  rw [logStep,angle,half_axis,Complex.exp_ofReal_mul_I_re,Real.arccos_cos hl hu.le]
  change _ = frame _ 0
  unfold axis
  rw [← frame_id,frame_scale,frame_sub,frame_scale]
  have hy := congrArg Complex.ofReal hx
  rw [Complex.ofReal_mul] at hy
  simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,mul_one,mul_zero,
    sub_zero,add_sub_cancel_left,← mul_assoc,hy]

theorem switch_log (Q : BasisChange) (A : Spin) :
    switch Q (logStep A) = logStep (switch Q A) := by
  rw [logStep,logStep,angle,angle,half_switch,
    map_real_smul _ (switch_continuous Q),map_sub,
    map_real_smul _ (switch_continuous Q),map_one]

theorem exp_logStep {A : Spin} (ha : Special A) (h : -1 < half A) : exp (logStep A) = A := by
  let z := Complex.exp (angle A * Complex.I)
  have hz := axis_special (Complex.norm_exp_ofReal_mul_I (angle A))
  have he : half A = half (axis z) := by
    unfold z
    rw [half_axis,Complex.exp_ofReal_mul_I_re,cos_angle ha]
  obtain ⟨V,hv,hV⟩ := same_trace ha hz he
  let Q : BasisChange := ⟨V,unit hv.1⟩
  have hh : switch Q A = axis z := hV
  apply (switch Q).injective
  change switch Q (exp (logStep A)) = switch Q A
  rw [NormedSpace.map_exp (switch Q) (switch_continuous Q),switch_log,hh]
  unfold z angle
  rw [log_axis (Real.arccos_nonneg _) (Real.arccos_lt_pi.mpr h),exp_axis]

end QGCT.Continuum
