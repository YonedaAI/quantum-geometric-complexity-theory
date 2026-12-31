module

public import QGCT.Quantum.SatContrastLower

/-!
# A total trace-distance budget for a reused quantum message
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

open SatAdaptive SatTrail Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable [Fintype J] [DecidableEq J]
    {δ : ℝ} {m : Pins C → BitString n → Bool}

/-- The label is included in the receiver's state. Both conditional
ensembles are averaged over the entire truthful earlier history. -/
def distance (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (F : BitString n → Finset (Pins C)) :=
  distinguish C e (SatAdvice.labeled ρ σ) (ones n) univ F

lemma distance_nonneg : 0 ≤ distance C e σ ρ F w x := traceDistance_nonneg _ _

def allowance (σ : BitString n → J) (s : ℕ) := 2 * Real.log 2 * (entropy σ + 2*s)

omit [Fintype J] [DecidableEq J] in
lemma allowance_nonneg (σ : BitString n → J) (s : ℕ) : 0 ≤ allowance σ s :=
  mul_nonneg (by positivity) (add_nonneg (entropy_nonneg σ) (by positivity))

/-- The contribution of a chosen gate is its conditional variance
times four and times the square of the trace distance between the
two receiver mixtures conditional on that gate. -/
theorem capacity (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    mean C F (fun w x => (score C e F w x * distance C e σ ρ F w x)^2) ≤ allowance σ s := by
  have h := div_le_div_of_nonneg_right
    (joint hf hp ht (SatAdvice.labeled_density hρ σ) (ones n)) (unit_pos n).le
  rw [mul_div_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (labeled_entropy hρ hs hr) (by positivity))

/-- Simultaneous dual bound for every real request weight, including
a weight chosen after observing the actual input and the circuit. -/
theorem weighted (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (f : Pins C → BitString n → ℝ) :
    mean C F (fun w x => f w x * (score C e F w x * distance C e σ ρ F w x)) ^ 2 ≤
      mean C F (fun w x => f w x ^ 2) * allowance σ s :=
  (mean_sq C F _ _).trans (mul_le_mul_of_nonneg_left (capacity hf hp ht hρ hs hr)
    (mean_nonneg fun _ _ => sq_nonneg _))


end QGCT.Quantum.SatContrast
