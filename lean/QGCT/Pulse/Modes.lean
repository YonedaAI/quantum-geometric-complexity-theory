module

public import QGCT.Pulse.Means

/-!
# Explicit discrepancy for every nonconstant character
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*} [Fintype ι]

variable (u x : UnitAddTorus ι) (m : ι → ℤ)

theorem mode_unit : ‖mFourier m x‖ = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,norm_prod,AddCircle.fourier_apply,Circle.norm_coe,
    prod_const_one]

theorem mode_translate : mFourier m (x+u) = mFourier m x * mFourier m u := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem mode_step (j : ℕ) : mFourier m (j • u) = mFourier m u ^ j := by
  induction j with
  | zero => simp [mFourier]
  | succ j h => rw [succ_nsmul,mode_translate,h,pow_succ]

variable {u m}

theorem mode_zero (hn : mFourier m u ≠ 1) : space (mFourier m) = 0 := by
  have h := integral_add_left_eq_self (μ := haar ι) (mFourier m) u
  simp only [mode_translate,integral_const_mul] at h
  by_contra hne
  apply hn
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

theorem estimate (hn : mFourier m u ≠ 1) (n : ℕ) :
    ‖diff u n (mFourier m)‖ ≤ (2 / ‖mFourier m u - 1‖) * (1/((n:ℝ)+1)) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  rw [diff_apply,mode_zero hn,sub_zero,avg_apply]
  simp only [mode_translate,mode_step,← mul_sum]
  rw [geom_sum_eq hn,norm_div,norm_mul,mode_unit,one_mul,norm_div,Complex.norm_natCast,
    Nat.cast_add,Nat.cast_one,one_div,← div_eq_mul_inv]
  have h := norm_sub_le (mFourier m u ^ (n+1)) (1:ℂ)
  rw [norm_pow,mode_unit,one_pow,norm_one,one_add_one_eq_two] at h
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (norm_nonneg _)) (by positivity)

theorem mode_limit (hn : mFourier m u ≠ 1) : Settles u (mFourier m) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (2 / ‖mFourier m u - 1‖)
  rw [mul_zero] at ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (estimate hn) ht)

theorem mode_all (hu : Aperiodic u) (m : ι → ℤ) : Settles u (mFourier m) := by
  by_cases h : mFourier m u = 1
  · rw [hu m h,mFourier_zero]
    have he (n : ℕ) : diff u n 1 = 0 := by
      ext y
      rw [diff_apply,avg_apply,space]
      simp [div_self (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)]
    simp only [Settles,he]
    exact tendsto_const_nhds
  exact mode_limit h

end QGCT.Pulse
