module

public import QGCT.Continuum.Velocity

/-!
# Uniform passage from small steps to finite rotations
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

omit [CompleteSpace E] [NormedAlgebra ℝ E] in
theorem accumulate {C : ℝ} (ha : ‖X‖ ≤ 1) (k : ℕ)
    (hb : ∀ j ≤ k, ‖Y^j‖ ≤ C) : ‖X^k-Y^k‖ ≤ k * (‖X-Y‖ * C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : ‖X * (X^k - Y^k)‖ ≤ ‖X^k - Y^k‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    have hh : ‖(X-Y)*Y^k‖ ≤ ‖X-Y‖ * C :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb k (by omega)) (norm_nonneg _))
    rw [show X^(k+1)-Y^(k+1) = X*(X^k-Y^k)+(X-Y)*Y^k by
      rw [pow_succ',pow_succ',mul_sub,sub_mul]; abel,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (ht.trans (ih fun j hj => hb j (by omega))) hh)

local instance : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E

theorem flow_pow (X : E) (n k : ℕ) :
    flow X n ^ k = exp (((k:ℝ)/n) • X) := by
  rw [flow,← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_mul_inv]

theorem Velocity.integrate (h : Velocity u X) (hu : ∀ n, ‖u n‖ ≤ 1) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => u n ^ ⌊s * (n:ℝ)⌋₊) atTop (𝓝 (exp (s • X))) := by
  let k (n : ℕ) := ⌊s*(n:ℝ)⌋₊
  have hc : Continuous (fun r : ℝ => exp (r • X)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hc.continuousOn
  have hp : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n => flow X n ^ k n) atTop (𝓝 (exp (s • X))) :=
    (hc.continuousAt.tendsto.comp hp).congr fun n => (flow_pow X n _).symm
  have hr : Tendsto (fun n => u n ^ k n - flow X n ^ k n) atTop (𝓝 0) := by
    have he := (hp.mul h.remainder).mul_const C
    rw [mul_zero,zero_mul] at he
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ he
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    refine (accumulate (Y := flow X n) (C := C) (hu n) (k n) ?_).trans_eq ?_
    · intro j hj
      rw [flow_pow]
      exact hC _ ⟨by positivity,(div_le_iff₀ hn').mpr
        ((Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hs hn'.le)))⟩
    field_simp
  exact (tendsto_sub_nhds_zero_iff.mp (by
    have hh := hr.add (tendsto_sub_nhds_zero_iff.mpr hf)
    rw [zero_add] at hh
    exact hh.congr fun n => sub_add_sub_cancel _ _ _))

end QGCT.Continuum
