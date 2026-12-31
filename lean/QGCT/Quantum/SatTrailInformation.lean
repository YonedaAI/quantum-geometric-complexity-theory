module

public import QGCT.Quantum.SatTrailVariance

/-!
# Demand measured in classical entropy and quantum memory
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable [Fintype J] [DecidableEq J]

/-- The mean number of requests times their total information budget
bounds the square of the conditional standard deviation sum. -/
theorem Schedule.memory (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F) :
    uncertaintySum C e F ^ 2 ≤ depth C F *
      (18 * Real.log 2 * (entropy σ + 2*s) + 24 * failure C e σ ρ read F) := by
  let h := fun w x => SatAdvice.choose (read w x)
  let τ := SatAdvice.labeled ρ σ
  have ha : Responsive C e h univ F :=
    fun x hx w hw y hy => congrArg SatAdvice.choose (hc x hx w hw y hy)
  have hu := hf.tally_sq hp ht
    (quantum_reserve C e t (ones n) (SatAdvice.labeled_density hρ σ) h) ha
  let E := energy (ones n) univ
  have hh : uncertaintySum C e F ^ 2 ≤ depth C F *
      ((supply C e τ h (ones n) univ F - E) / E) := by
    rw [uncertaintySum,depth,div_pow,div_mul_div_comm]
    change _ ≤ _ / (E*E)
    rw [← sq]
    exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ depth_nonneg)
  unfold E h τ
  rw [supply,add_assoc,add_sub_cancel_left,add_div,mul_div_assoc,mul_div_assoc,measured]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (labeled_entropy hρ hs hr) (by positivity)) _

theorem Schedule.memory_reliable (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F)
    (hd : ReliableAlong C e σ ρ read F) :
    uncertaintySum C e F ^ 2 ≤ depth C F * (18 * Real.log 2 * (entropy σ + 2*s)) := by
  have hh := hf.memory hp ht hρ hs hr hc
  rwa [hd.zero,mul_zero,add_zero] at hh


end QGCT.Quantum.SatTrail
