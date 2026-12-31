module

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumPinsker
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Algebra.Order.WithTop
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Binary testing variation paid by von Neumann information

Uses CSLib Frontier's finite Holevo identity, POVM trace-distance
bound and quantum Pinsker inequality.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open scoped Classical BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ σ τ : Matrix H H ℂ} {Y : Type} [Fintype Y]

open Cslib.ForMathlib.WithTop (mul_le_mul_of_nonneg_coe_left)

/-- One effect is enough to lower bound relative entropy in nats.
The reference state may be singular. -/
lemma testing (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (M : POVM Bool H) :
    ((2 * (M.densityProb ρ true - M.densityProb σ true)^2 : ℝ) : WithTop ℝ) ≤
      relativeEntropy ρ σ := by
  have ht := M.abs_sum_densityProb_sub_le_traceDistance {true} hρ hσ
  rw [sum_singleton,sum_singleton,traceDistance] at ht
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (traceNorm_sub_sq_div_two_le_relativeEntropy hρ hσ)
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hu
  linarith only [hu]

variable [DecidableEq Y]

/-- Any binary observable's variation across an ensemble is charged
to that ensemble's Holevo information. This is in bits on the right. -/
theorem variation (p : PMF Y) {w : Y → Matrix H H ℂ}
    (h : ∀ y, IsDensityMatrix (w y)) (M : POVM Bool H) :
    (∑ y, (p y).toReal * (2 * (M.densityProb (w y) true -
      M.densityProb (∑ i, (p i).toReal • w i) true)^2)) ≤
        Real.log 2 * holevoInformation p w := by
  have hm := (isDensityMatrix_classicalQuantumState p h).partialTraceRight
  rw [partialTraceRight_classicalQuantumState] at hm
  rw [← WithTop.coe_le_coe,← mutualInformation_classicalQuantumState_eq_holevoInformation p h,
    mutualInformation_classicalQuantumState p h,partialTraceRight_classicalQuantumState,WithTop.coe_sum]
  refine sum_le_sum fun y _ => ?_
  rw [WithTop.coe_mul]
  exact mul_le_mul_of_nonneg_coe_left ENNReal.toReal_nonneg (testing (h y) hm M)


end QGCT.Quantum.SatAdaptive
