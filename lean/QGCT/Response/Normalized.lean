module

public import QGCT.Response.Profiles

/-!
# A divergent signal can vanish on every normalized thermal input

The vanishing estimate is uniform in the phase and in the unit
output vector. The detector is chosen before the EXP language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open QGCT.Uniform QGCT.Uniform.Level Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Topology InnerProductSpace

namespace QGCT.Response

variable {e : Pairs} {z : ℂ} (hz : ‖z‖ < 1) (he : Preserves e) (b : Bool)

def prepared := (‖ket hz he b‖ : ℂ)⁻¹ • ket hz he b

theorem prepared_norm (hp : 0 < partition ‖z‖) : ‖prepared hz he b‖ = 1 := by
  have h : ‖ket hz he b‖ ≠ 0 := by
    rw [← ket_sq he hz b] at hp
    intro hn
    simp [hn] at hp
  rw [prepared,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ h]

theorem relative_power (v : Reading) : ‖(noClick v).commutator e (prepared hz he true)‖^2 =
    intensity (contrast v e) ‖z‖ / partition ‖z‖ := by
  rw [prepared,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),mul_pow,inv_pow,ket_sq,weighted,div_eq_mul_inv,mul_comm]

def Fades (U : Detector) (v : Reading) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ z : ℂ, ‖z‖ = r → ∀ hz : ‖z‖ < 1,
    ‖prepared hz U.preserves true‖ = 1 ∧
    ‖(noClick v).commutator U.pair (prepared hz U.preserves true)‖ < ε ∧
    ∀ w : Hilbert, ‖w‖ ≤ 1 →
      ‖⟪w,(noClick v).commutator U.pair (prepared hz U.preserves true)⟫_ℂ‖ < ε

variable {U : Detector} {A : Set Word} {v : Reading}

theorem fades (hs : SparseTests U) (ha : A ∈ EXP encBits) (hv : Faithful A v) :
    Fades U v := by
  intro ε hε
  have ht := (harmonic hs ha hv).normalized (contrast_le _ _)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity)),
    escapes.eventually (eventually_gt_atTop 0)] with r hr hp
  intro z heq hz
  subst r
  have hl : 0 < partition ‖z‖ := hp
  have h : ‖(noClick v).commutator U.pair (prepared hz U.preserves true)‖ < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [relative_power]
    exact hr
  refine ⟨prepared_norm hz _ _ hl,h,fun w hw => ?_⟩
  exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)) h

theorem fades_all : ∃ U : Detector,
    (∀ A ∈ EXP encBits, ∀ v, Faithful A v → Fades U v) ∧
    Surges (traceSignal U.pair (detect diagonal)) ∧
    Tendsto (intensity (contrast (detect diagonal) U.pair)) (𝓝[<] 1) atTop ∧
    Fades U (detect diagonal) := by
  obtain ⟨U,hu⟩ := thin
  exact ⟨U,fun _ ha _ hv => fades hu ha hv,control U,radial_control U,
    fades hu (E_subset_EXP diagonal_E) (faithful_indicator _)⟩

theorem fades_cycle (hs : SparseTests U) {C : Cycle} (E : Lift C.verifier)
    (hv : Observed E.verifier v) :
    Fades U v ∧ (P encBits ≠ NP encBits ↔ Surges (traceSignal U.pair v)) ∧
      (P encBits ≠ NP encBits ↔ Tendsto (intensity (contrast v U.pair)) (𝓝[<] 1) atTop) :=
  ⟨fades hs (NP_subset_EXP E.verifier.in_NP) (faithful_of_calibrated hv.calibration),
    singularity U E hv.calibration,positive_transfer U E hv⟩

end QGCT.Response
