module

public import QGCT.Response.Contrast

/-!
# The response alternative for the length-preserving dynamics

All the measurements of a fixed prefix verifier give the same
alternative. A continuous limit at even one boundary point is
equivalent to P = NP. No outcome of this alternative is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding QGCT.Uniform QGCT.Uniform.Level
open Filter Metric
open scoped Topology

namespace QGCT.Response

variable (U : Detector) {A : Set Word} {v : Reading}

def traceSignal (e : Pairs) (v : Reading) := signal (contrast v e)

theorem disk (e : Pairs) (v : Reading) :
    DifferentiableOn ℂ (traceSignal e v) (ball 0 1) := holomorphic (contrast_le v e)

theorem alternative (ha : A ∈ EXP encBits) (hv : Faithful A v) :
    (Advice A ∧ Fast (contrast v U.pair) ∧ Differentiable ℂ (traceSignal U.pair v)) ∨
    (¬ Advice A ∧ Surges (traceSignal U.pair v)) := by
  by_cases h : Advice A
  · have hd := decay hv U.preserves (h.agrees U.preserves)
    exact Or.inl ⟨h,hd,hd.entire⟩
  exact Or.inr ⟨h,peaks hv U.preserves (U.oriented_often ha h)⟩

theorem control : Surges (traceSignal U.pair (detect diagonal)) :=
  peaks (faithful_indicator diagonal) U.preserves (U.oriented_often
    (E_subset_EXP diagonal_E) no_advice)

theorem limit_iff (ha : A ∈ EXP encBits) (hv : Faithful A v)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (∃ L : ℂ, Tendsto (traceSignal U.pair v) (𝓝[ball 0 1] ζ) (𝓝 L)) ↔ Advice A := by
  rcases alternative U ha hv with ⟨h,_,hd⟩|⟨h,hc⟩
  · exact iff_of_true ⟨_,hd.continuous.continuousAt.continuousWithinAt.tendsto⟩ h
  exact iff_of_false (by rintro ⟨L,hL⟩; exact hc.no_limit hζ L hL) h

variable {C : Cycle} (E : Lift C.verifier)

theorem cycle_alternative (hv : Calibrated E.verifier v) :
    (P encBits = NP encBits ∧ Fast (contrast v U.pair) ∧
      Differentiable ℂ (traceSignal U.pair v)) ∨
    (P encBits ≠ NP encBits ∧ Surges (traceSignal U.pair v)) := by
  have he := alternative U (NP_subset_EXP E.verifier.in_NP) (faithful_of_calibrated hv)
  rw [Lift.advice_iff (C := C) E] at he
  exact he

theorem singularity (hv : Calibrated E.verifier v) :
    P encBits ≠ NP encBits ↔ Surges (traceSignal U.pair v) := by
  rcases cycle_alternative U E hv with ⟨h,_,he⟩|⟨h,hc⟩
  · exact iff_of_false (not_not.mpr h) (fun hp => hp.not_entire he)
  exact iff_of_true h hc

theorem entire_iff (hv : Calibrated E.verifier v) :
    P encBits = NP encBits ↔ Differentiable ℂ (traceSignal U.pair v) := by
  rcases cycle_alternative U E hv with ⟨h,_,he⟩|⟨h,hc⟩
  · exact iff_of_true h he
  exact iff_of_false h hc.not_entire

theorem boundary_iff (hv : Calibrated E.verifier v) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    P encBits = NP encBits ↔
      ∃ L : ℂ, Tendsto (traceSignal U.pair v) (𝓝[ball 0 1] ζ) (𝓝 L) := by
  rw [limit_iff U (NP_subset_EXP E.verifier.in_NP) (faithful_of_calibrated hv) hζ,
    Lift.advice_iff (C := C) E]

end QGCT.Response
