module

public import QGCT.Quantum.SatContrastCoverage

/-!
# Operational equivalence including arbitrary finite local channels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

open Cslib Cslib.Quantum Matrix
open scoped Classical BigOperators ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {ρ τ : Matrix H H ℂ} {δ : ℝ}

/-- The receiver chooses any finite Kraus channel, then a finite POVM
and a decision event. Both candidate states undergo the same channel. -/
def Extracts (ρ τ : Matrix H H ℂ) (δ : ℝ) :=
  ∃ (X O : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype O)
      (J : Type) (S : Finset J) (K : J → Matrix X H ℂ)
      (M : POVM O X) (E : Finset O),
    (∑ j ∈ S, (K j)ᴴ * K j) = 1 ∧
      δ ≤ |(∑ a ∈ E, M.densityProb (∑ j ∈ S, K j * ρ * (K j)ᴴ) a) -
        ∑ a ∈ E, M.densityProb (∑ j ∈ S, K j * τ * (K j)ᴴ) a|

theorem extracts_iff (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) :
    Extracts ρ τ δ ↔ δ ≤ traceDistance ρ τ := by
  constructor
  · rintro ⟨X,O,_,_,_,J,S,K,M,E,hK,h⟩
    exact (h.trans (M.abs_sum_densityProb_sub_le_traceDistance E
      (hρ.kraus S K hK) (hτ.kraus S K hK))).trans (traceDistance_kraus_le S K hK _ _)
  intro h
  have hd := hρ.posSemidef.isHermitian.sub hτ.posSemidef.isHermitian
  refine ⟨H,Bool,inferInstance,inferInstance,inferInstance,Unit,{()},fun _ => 1,
    helstromPOVM hd,{false},by simp,?_⟩
  simp only [sum_singleton,conjTranspose_one,one_mul,mul_one]
  rw [helstromPOVM_densityProb_sub_false hd (by rw [hρ.trace_eq_one,hτ.trace_eq_one]),
    abs_of_nonneg (traceDistance_nonneg _ _)]
  exact h


end QGCT.Quantum.SatContrast
