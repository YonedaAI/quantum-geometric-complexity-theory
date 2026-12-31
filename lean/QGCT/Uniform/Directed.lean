module

public import QGCT.Uniform.Amplifier
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed

/-!
# A single family of directed Hamiltonian-cycle measurements

The same polynomial verifier works for every universal sequence.
We quantify over all polynomial verifiers that agree on valid graph
encodings, so no choice made on malformed words affects the criterion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter

namespace QGCT.Uniform

structure Cycle where
  verifier : Description
  correct : encGraph ⁻¹' verifier.language = DirHamCycle

theorem exists_cycle : Nonempty Cycle := by
  have h₁ : DirHamCycle ∈ SigmaP 1 encGraph := by
    rw [SigmaP_one]
    exact DirHamCycle_npComplete.1
  obtain ⟨B,hb,he⟩ := exists_mem_SigmaP_encBits_preimage h₁
  rw [SigmaP_one] at hb
  obtain ⟨D,hD⟩ := (Description.mem_NP_iff B).mp hb
  exact ⟨⟨D,by rw [hD,he]⟩⟩

namespace Cycle

variable (C : Cycle)

theorem easy_iff : C.verifier.language ∈ P encBits ↔ P encBits = NP encBits := by
  constructor
  · rintro ⟨f,hf,he⟩
    have hc : DirHamCycle ∈ P encGraph := by
      rw [← C.correct]
      exact ⟨fun G => f (encGraph G),hf.comp (ComputableInPolyTime.of_eq fun _ => rfl),
        fun G => he (encGraph G)⟩
    exact DirHamCycle_npComplete.P_eq_NP_of_mem_P hc encBits
  exact fun h => h.symm ▸ C.verifier.in_NP

def reading := C.verifier.signal.reading

theorem dichotomy (U : Universal) :
    (P encBits = NP encBits ∧ IsCompactOperator (C.reading.commutator U.pair)) ∨
    (P encBits ≠ NP encBits ∧ essential (C.reading.commutator U.pair) = 1) := by
  by_cases h : P encBits = NP encBits
  · exact Or.inl ⟨h,(compact_iff _).mpr (C.verifier.signal.vanishing h U)⟩
  exact Or.inr ⟨h,U.unit_signal (mt C.easy_iff.mp h)⟩

theorem criterion (U : Universal) :
    P encBits ≠ NP encBits ↔ essential (C.reading.commutator U.pair) = 1 := by
  rcases C.dichotomy U with ⟨h,hc⟩|⟨h,hc⟩
  · exact iff_of_false (not_not.mpr h) (ne_of_eq_of_ne ((compact_iff _).mp hc) zero_ne_one)
  exact iff_of_true h hc

theorem computed :
    P encBits ≠ NP encBits ↔ ∃ S : Quiet, essential (C.reading.commutator S.pair) = 1 := by
  refine ⟨fun h => Quiet.signal_witness (mt C.easy_iff.mp h),?_⟩
  rintro ⟨S,hs⟩ h
  exact zero_ne_one (((compact_iff _).mp (C.verifier.signal.quiet h S)).symm.trans hs)

theorem approximation :
    P encBits ≠ NP encBits ↔ C.reading.radius = 1/2 := by
  obtain ⟨U⟩ := exists_universal
  have he : essential (C.reading.commutator U.pair) = 2*C.reading.radius :=
    C.reading.metric_identity U C.verifier.signal.cuts
  rw [C.criterion U,he]
  constructor <;> intro h <;> linarith

theorem covers_all (U : Universal) :
    IsCompactOperator (C.reading.commutator U.pair) ↔
      ∀ R : Ratio, IsCompactOperator (R.reading.commutator U.pair) := by
  refine ⟨fun hc R => (compact_iff _).mpr (R.vanishing ?_ U),fun h => h C.verifier.signal⟩
  by_contra h
  exact zero_ne_one (((compact_iff _).mp hc).symm.trans ((C.criterion U).mp h))

end Cycle
end QGCT.Uniform
