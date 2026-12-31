module

public import QGCT.Ensemble.Uniform
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# First-order motions in a real Banach algebra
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

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  {u v : ℕ → E} {X Y : E} {s : ℝ}

def Velocity (u : ℕ → E) (X : E) :=
  Tendsto (fun n : ℕ => (n:ℝ) • (u n - 1)) atTop (𝓝 X)

def flow (X : E) (n : ℕ) := exp ((n:ℝ)⁻¹ • X)

theorem inv_steps :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
  (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
    (nhdsGT_le_nhdsNE _)

theorem flow_velocity (X : E) : Velocity (flow X) X := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_exp_smul_const X (0:ℝ))).comp inv_steps
  simpa only [Velocity,flow,Function.comp_def,zero_smul,exp_zero,zero_add,inv_inv,one_mul] using h

omit [CompleteSpace E] in
theorem Velocity.small (h : Velocity u X) : Tendsto u atTop (𝓝 1) := by
  have hs := (tendsto_nhds_of_tendsto_nhdsWithin inv_steps).smul h
  rw [zero_smul] at hs
  apply tendsto_sub_nhds_zero_iff.mp
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0) _

omit [CompleteSpace E] in
theorem Velocity.mul (h : Velocity u X) (k : Velocity v Y) : Velocity (u*v) (X+Y) := by
  have hs := (Tendsto.mul h k.small).add k
  rw [mul_one] at hs
  refine hs.congr fun n => ?_
  change (n:ℝ) • (u n - 1) * v n + (n:ℝ) • (v n - 1) = (n:ℝ) • (u n * v n - 1)
  rw [smul_mul_assoc,← smul_add,sub_mul,one_mul]
  congr 1
  abel

omit [CompleteSpace E] in
theorem Velocity.conjugate (h : Velocity u X) {A B : E} (ha : A * B = 1) :
    Velocity (fun n => A * u n * B) (A * X * B) := by
  refine ((tendsto_const_nhds (x := A) |>.mul h).mul (tendsto_const_nhds (x := B))).congr
    fun n => ?_
  rw [mul_smul_comm,smul_mul_assoc,mul_sub,mul_one,sub_mul,ha]

theorem Velocity.remainder (h : Velocity u X) :
    Tendsto (fun n : ℕ => (n:ℝ) * ‖u n - flow X n‖) atTop (𝓝 0) := by
  have he := (Tendsto.sub h (flow_velocity X)).norm
  rw [sub_self,norm_zero] at he
  exact he.congr fun n => by
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]

end QGCT.Continuum
