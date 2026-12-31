module

public import QGCT.Quantum.SatAdaptiveShared

/-!
# Per-request success and concentrated failures
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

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

open SatConditional Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

/-- A request succeeds if the appropriate binary outcome has
probability at least 2/3. -/
def Reliable (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (P : Finset (Pins C)) :=
  ∀ w ∈ P, ∀ x,
    if observe C e w x then 2/3 ≤ (decoder w x).densityProb (ρ x) true
    else (decoder w x).densityProb (ρ x) true ≤ 1/3

lemma Reliable.exact (h : Reliable C e ρ decoder P) (p : BitString n → ℝ) (s : ℕ) :
    price C e ρ decoder p P s = 36 * Real.log 2 * s := by
  have hd (w) (hw : w ∈ P) (x) : deficit C e ρ decoder (1/3) (2/3) w x = 0 := by
    have hh := h w hw x
    unfold deficit
    apply max_eq_left
    split at hh <;> simp only [*,ite_true,ite_false,Bool.false_eq_true] <;> linarith
  have he : total C e ρ decoder (1/3) (2/3) p P univ = 0 :=
    sum_eq_zero fun w hw => sum_eq_zero fun x _ => by rw [hd w hw x,mul_zero]
  rw [price,shortfall,he,zero_div,mul_zero,add_zero]

/-- A uniform bound on the total deficit per input is sufficient.
Bad requests can vary arbitrarily from input to input. -/
lemma price_bound {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ x, ∑ w ∈ P, deficit C e ρ decoder (1/3) (2/3) w x ≤ a)
    (p : BitString n → ℝ) (s : ℕ) :
    price C e ρ decoder p P s ≤ 36 * Real.log 2 * s + 24 * a := by
  unfold price
  gcongr
  rcases (energy_nonneg p univ).eq_or_lt with h|h
  · simpa only [shortfall,← h,div_zero] using ha
  rw [shortfall,div_le_iff₀ h,total,mul_comm,energy,sum_mul]
  unfold debt
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (he _) (sq_nonneg _)


end QGCT.Quantum.SatAdaptive
