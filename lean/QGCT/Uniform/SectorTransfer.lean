module

public import QGCT.Uniform.Removal
public import QGCT.Uniform.Transfer
public import QGCT.Uniform.SectorDiagonal

/-!
# A single computable, length-preserving dynamics

The same detector classifies all EXP predicates up to constant advice,
gives an unconditional unit signal on an explicit E predicate, and
tests uniform separation on the prefix language of any fixed verifier
for directed Hamiltonian cycle. Neither the dynamics nor the verifier
requires a decision about P versus NP in its existence proof.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter

namespace QGCT.Uniform.Level

variable {C : Cycle} (E : Lift C.verifier)

theorem Lift.advice_iff :
    Advice E.verifier.language ↔ P encBits = NP encBits := by
  refine ⟨fun h => C.easy_iff.mp (E.removal h),fun h => of_poly ?_⟩
  exact h.symm ▸ E.verifier.in_NP

theorem advice_collapse :
    P encBits = NP encBits ↔ ∀ L ∈ NP encBits, Advice L := by
  constructor
  · exact fun h _ hL => of_poly (h.symm ▸ hL)
  intro h
  obtain ⟨C⟩ := exists_cycle
  obtain ⟨D⟩ := exists_lift C.verifier
  exact (Lift.advice_iff (C := C) D).mp (h _ D.verifier.in_NP)

variable (U : Detector) {v : Reading}

theorem length_transfer (hv : Calibrated E.verifier v) :
    P encBits ≠ NP encBits ↔ essential (v.commutator U.pair) = 1 := by
  rw [hv.swap,← U.gap (NP_subset_EXP E.verifier.in_NP),Lift.advice_iff (C := C) E]

theorem length_compact (hv : Calibrated E.verifier v) :
    IsCompactOperator (v.commutator U.pair) ↔ P encBits = NP encBits := by
  rw [compact_iff,hv.swap,← compact_iff,← U.classification (NP_subset_EXP E.verifier.in_NP),
    Lift.advice_iff (C := C) E]

theorem length_all (hv : Calibrated E.verifier v) :
    IsCompactOperator (v.commutator U.pair) ↔
      ∀ R : Ratio, ∀ S : Quiet, IsCompactOperator (R.reading.commutator S.pair) := by
  rw [length_compact E U hv]
  refine ⟨fun h R S => R.quiet h S,fun h => ?_⟩
  exact (length_compact E U (calibrated_signal _)).mp (h E.verifier.signal U.toQuiet)

theorem uniform_sector :
    ∃ (S : Quiet) (D : Description),
      Preserves S.pair ∧
      (∀ x, (swap S.pair x).length = x.length) ∧
      (∀ A ∈ EXP encBits, Advice A ↔ IsCompactOperator ((detect A).commutator S.pair)) ∧
      essential ((detect diagonal).commutator S.pair) = 1 ∧
      Observed D D.signal.reading ∧
      ∀ w, Observed D w →
        ((P encBits ≠ NP encBits) ↔ essential (w.commutator S.pair) = 1) ∧
        ((P encBits = NP encBits) ↔ IsCompactOperator (w.commutator S.pair)) := by
  obtain ⟨C⟩ := exists_cycle
  obtain ⟨D⟩ := exists_lift C.verifier
  obtain ⟨T⟩ := exists_detector
  exact ⟨T.toQuiet,D.verifier,T.preserves,T.preserves.invariant,fun _ => T.classification,
    T.control,observed_signal _,fun _ hw => ⟨length_transfer D T hw.calibration,
      (length_compact D T hw.calibration).symm⟩⟩

end QGCT.Uniform.Level
