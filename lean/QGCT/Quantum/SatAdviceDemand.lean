module

public import QGCT.Quantum.SatAdviceDeletion

/-!
# Expected cost of the requests still needed on each history
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

def remaining (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (x : BitString n) :=
  R.filter fun w => openAt C e R θ w x

/-- Input-weighted mean of the sum over the requests that survive
deletion at that input. -/
def failure (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (p : BitString n → ℝ) :=
  (∑ x, p x ^ 2 * ∑ w ∈ remaining C e R θ x, deficit C e ρ decoder (1/3) (2/3) w x) /
    energy p univ

lemma failure_nonneg : 0 ≤ failure C e R θ ρ decoder p :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => le_max_left _ _)) (energy_nonneg _ _)

lemma failure_eq (hρ : ∀ x, IsDensityMatrix (ρ x))
    (R : Finset (Pins C)) (e : BitString n → BitString L) (θ : BitString n → I)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (p : BitString n → ℝ) :
    shortfall C e ρ (patch C e R θ decoder) (1/3) (2/3) p R = failure C e R θ ρ decoder p := by
  unfold failure shortfall SatAdaptive.total debt
  rw [sum_comm]
  simp only [deficit_patch hρ,← mul_sum,remaining,sum_filter]

lemma remaining_subset (hz : Determines C e R P θ) (x : BitString n) :
    remaining C e R θ x ⊆ P :=
  fun _ hw => open_subset hz (mem_filter.mp hw).1 (mem_filter.mp hw).2

lemma failure_bound (hz : Determines C e R P θ)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (p : BitString n → ℝ) :
    failure C e R θ ρ decoder p ≤ shortfall C e ρ decoder (1/3) (2/3) p P := by
  unfold failure shortfall SatAdaptive.total debt
  conv_rhs => rw [sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (energy_nonneg _ _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (remaining_subset hz x) fun _ _ _ => le_max_left _ _) (sq_nonneg _)

lemma failure_zero (hz : Determines C e R P θ) (hc : Reliable C e ρ decoder P)
    (p : BitString n → ℝ) : failure C e R θ ρ decoder p = 0 := by
  have he := hc.exact p 0
  rw [SatAdaptive.price] at he
  exact le_antisymm ((failure_bound hz ρ decoder p).trans (by linarith only [he])) failure_nonneg


end QGCT.Quantum.SatAdvice
