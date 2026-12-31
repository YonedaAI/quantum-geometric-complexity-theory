module

public import QGCT.Response.Intensity

/-!
# Uniform transfer with no complex phase cancellation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding QGCT.Uniform QGCT.Uniform.Level Filter
open scoped Topology

namespace QGCT.Response

variable {e : Pairs} {v : Reading} {a : ℕ → ℂ}

theorem Fast.square (h : Fast a) (ha : ∀ i, ‖a i‖ ≤ 1) :
    Summable (fun i => ‖a i‖^2) := by
  have hs : Summable (fun i => ‖a i‖) := by simpa using h.bound zero_lt_one
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
    pow_le_of_le_one (norm_nonneg _) (ha i) (by decide : 2 ≠ 0)) hs

theorem threshold (ha : ∀ i, ‖a i‖ ≤ 1) :
    Tendsto (intensity a) (𝓝[<] 1) atTop ↔ ¬Summable (fun i => ‖a i‖^2) := by
  refine ⟨fun h hs => ?_,diverges ha⟩
  obtain ⟨r,hr,hr'⟩ := ((converges ha hs).eventually
    (gt_mem_nhds (lt_add_one (∑' i, ‖a i‖^2))) |>.and
      (h.eventually (eventually_ge_atTop _))).exists
  exact (not_lt.mpr hr') hr

theorem norm_bound (he : Preserves e) (v : Reading) {z : ℂ} (hz : ‖z‖ < 1) :
    intensity (contrast v e) ‖z‖ ≤ ‖ket hz he true‖^2 := by
  rw [← weighted he v hz]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((noClick v).commutator_norm _))

variable (U : Detector) {A : Set Word}

theorem radial (ha : A ∈ EXP encBits) (hv : Faithful A v) :
    ¬Advice A ↔ Tendsto (intensity (contrast v U.pair)) (𝓝[<] 1) atTop := by
  rw [threshold (contrast_le _ _)]
  refine ⟨fun h => ?_,fun h hp => ?_⟩
  · exact nonsummable (by norm_num : 0 < (1:ℝ)/2)
      ((U.oriented_often ha h).mono fun _ hn => contrast_high hv U.preserves hn)
  exact h ((decay hv U.preserves (hp.agrees U.preserves)).square (contrast_le _ _))

theorem radial_control :
    Tendsto (intensity (contrast (detect diagonal) U.pair)) (𝓝[<] 1) atTop :=
  (radial U (E_subset_EXP diagonal_E) (faithful_indicator diagonal)).mp no_advice

variable {C : Cycle} (E : Lift C.verifier)

theorem positive_transfer (hv : Observed E.verifier v) :
    P encBits ≠ NP encBits ↔
      Tendsto (intensity (contrast v U.pair)) (𝓝[<] 1) atTop := by
  rw [← radial U (NP_subset_EXP E.verifier.in_NP)
    (faithful_of_calibrated hv.calibration),Lift.advice_iff (C := C) E]

theorem finite_response (hv : Observed E.verifier v) (h : P encBits = NP encBits) :
    Tendsto (intensity (contrast v U.pair)) (𝓝[<] 1)
      (𝓝 (∑' n, ‖contrast v U.pair n‖^2)) := by
  have hs := (Lift.advice_iff (C := C) E).mpr h
  have hd := decay (faithful_of_calibrated hv.calibration) U.preserves (hs.agrees U.preserves)
  exact converges (contrast_le _ _) (hd.square (contrast_le _ _))

end QGCT.Response
