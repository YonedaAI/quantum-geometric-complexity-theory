module

public import QGCT.Continuum.Logarithm

/-!
# Reconstructing a continuous logarithm from three real coefficients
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

theorem c_pure : c.re = 0 := by
  have h := congrArg Complex.re conj_c
  simp at h
  linarith

theorem resolve {u : ℂ} (hu : u.re = 0) : (↑(u.im/c.im):ℂ) * c = u := by
  apply Complex.ext
  · simp [hu,c_pure]
  simp [div_mul_cancel₀ _ c_ne]

theorem assembled {A : Spin} (ha : A = frame (A 0 0) (A 0 1)) (hr : (A 0 0).re = 0) :
    A = ((A 0 0).im / c.im) • H + (A 0 1).re • frame 0 1 +
        (A 0 1).im • frame 0 Complex.I := by
  rw [H,frame_scale,frame_scale,frame_scale,frame_add,frame_add]
  simp only [resolve hr,mul_zero,add_zero,zero_add,mul_one,Complex.re_add_im]
  exact ha

theorem decompose {A : Spin} (ha : Special A) :
    logStep A = ((logStep A 0 0).im / c.im) • H + (logStep A 0 1).re • frame 0 1 +
      (logStep A 0 1).im • frame 0 Complex.I := by
  have hh : logStep A = frame (logStep A 0 0) (logStep A 0 1) := by
    let r := (Real.sinc (angle A))⁻¹
    have he : logStep A = r • (frame (A 0 0) (A 0 1) - half A • frame 1 0) := by
      rw [frame_id,← ha.shape]
      rfl
    rw [he,frame_scale,frame_sub,frame_scale]
    rfl
  have hr : (logStep A 0 0).re = 0 := by simp [logStep,Complex.real_smul,read_half ha]
  exact assembled hh hr

theorem log_zero : logStep 1 = 0 := by simp [logStep]

theorem log_continuous {X : Board} (h : ∀ t, -1 < half (X t)) :
    Continuous (fun t => logStep (X t)) := by
  have ht : Continuous (fun t => half (X t)) := half_continuous.comp X.continuous
  have hc : Continuous (fun t => Real.sinc (angle (X t))) :=
    Real.continuous_sinc.comp (Real.continuous_arccos.comp ht)
  have hn (t : Site) : Real.sinc (angle (X t)) ≠ 0 := by
    apply (Real.sinc_pos _).ne'
    rw [angle,abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_lt_pi.mpr (h t)
  exact (hc.inv₀ hn).smul (X.continuous.sub (ht.smul continuous_const))

end QGCT.Continuum
