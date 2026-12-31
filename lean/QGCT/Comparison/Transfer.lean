module

public import QGCT.Comparison.Simulation

/-!
# P versus NP from locally polynomial records

The source language may be measured by any of the calibrated
observations. Alternatively, all entries in the entire experiment
can be made polynomial-time functions of the full basis labels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open QGCT.Response

variable {v : Reading} {C : Cycle}

theorem direct (h : Reliable C.verifier.language v) :
    (P encBits = NP encBits ↔ ‖probe false v‖ < 1) ∧
    (P encBits ≠ NP encBits ↔ ‖probe false v‖ = 1) ∧
    (P encBits ≠ NP encBits ↔ essential (probe false v) = 1) := by
  have eq : (P encBits = NP encBits) ↔ Easy false C.verifier.language := C.easy_iff.symm
  exact ⟨eq.trans h.strict.symm,(not_congr eq).trans h.ordinary.symm,
    (not_congr eq).trans h.essential.symm⟩

theorem conserved (E : Lift C.verifier) (h : Reliable E.verifier.language v) :
    (P encBits = NP encBits ↔ ‖probe true v‖ < 1) ∧
    (P encBits ≠ NP encBits ↔ ‖probe true v‖ = 1) ∧
    (P encBits ≠ NP encBits ↔ essential (probe true v) = 1) := by
  simp [h.strict,h.ordinary,h.essential,← Lift.advice_iff (C := C) E,Easy]

theorem measurement (C : Cycle) (hv : Observed C.verifier v) :
    (P encBits = NP encBits ↔ ‖probe false (observe v)‖ < 1) ∧
    (P encBits ≠ NP encBits ↔ ‖probe false (observe v)‖ = 1) ∧
    (P encBits ≠ NP encBits ↔ essential (probe false (observe v)) = 1) :=
  direct (C := C) (reliable (faithful_of_calibrated hv.calibration))

theorem projected (C : Cycle) :
    ∃ i : ℕ, Decides i C.verifier.language ∧ mask i ∈ P encBits ∧
      (P encBits = NP encBits ↔ ‖probe false (detect (mask i))‖ < 1) ∧
      (P encBits ≠ NP encBits ↔ ‖probe false (detect (mask i))‖ = 1) ∧
      (P encBits ≠ NP encBits ↔ essential (probe false (detect (mask i))) = 1) := by
  obtain ⟨i,hi⟩ := indexed (isDecidable_of_mem_EXP (NP_subset_EXP C.verifier.in_NP))
  exact ⟨i,hi,mask_poly _,direct (C := C) hi.reliable⟩

theorem joint (C : Cycle) (E : Lift C.verifier) {w : Reading}
    (hv : Observed C.verifier v) (hw : Observed E.verifier w) (U : Detector) :
    (P encBits ≠ NP encBits ↔ ‖probe false (observe v)‖ = 1) ∧
    (‖probe false (observe v)‖ = 1 ↔ essential (probe true (observe w)) = 1) ∧
    (essential (probe true (observe w)) = 1 ↔ essential (w.commutator U.pair) = 1) := by
  have h₁ := (measurement C hv).2.1
  have h₂ := (conserved (C := C) E (reliable (faithful_of_calibrated hw.calibration))).2.2
  exact ⟨h₁,h₁.symm.trans h₂,h₂.symm.trans (length_transfer (C := C) E U hw.calibration)⟩

theorem diagonal_control {f : Reading} (hf : Reliable diagonal f) (s : Bool) :
    essential (probe s f) = 1 := by
  apply hf.unit
  cases s
  · exact mt of_poly no_advice
  exact no_advice

end QGCT.Comparison
