module

public import QGCT.Quantum.SatTrailSegment

/-!
# Weight each request by its conditional standard deviation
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

def variation (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (w : Pins C) :=
  Real.sqrt (4 * energy p (side C e A w true) * energy p (side C e A w false))

/-- Twice the conditional standard deviation of the requested bit
under the probability measure proportional to p squared. -/
def uncertainty (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (w : Pins C) :=
  variation C e p A w / energy p A

lemma variation_sq (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (w : Pins C) :
    variation C e p A w ^ 2 = 4 * energy p (side C e A w true) * energy p (side C e A w false) :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (energy_nonneg _ _)) (energy_nonneg _ _))

lemma variation_nonneg : 0 ≤ variation C e p A w := Real.sqrt_nonneg _

lemma variation_le : variation C e p A w ≤ energy p A := by
  obtain ⟨he,hd⟩ := sides C e A w
  have ht : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  refine le_of_sq_le_sq ?_ (energy_nonneg _ _)
  rw [variation_sq,ht]
  linarith only [sq_nonneg (energy p (side C e A w true) - energy p (side C e A w false))]

lemma uncertainty_nonneg : 0 ≤ uncertainty C e p A w :=
  div_nonneg variation_nonneg (energy_nonneg _ _)

lemma uncertainty_le : uncertainty C e p A w ≤ 1 := by
  rcases (energy_nonneg p A).eq_or_lt with h|h
  · simp [uncertainty,← h]
  exact (div_le_iff₀ h).mpr (by rw [one_mul];exact variation_le)

lemma variation_eq (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (w : Pins C) :
    energy p A * uncertainty C e p A w = variation C e p A w := by
  rcases (energy_nonneg p A).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact le_antisymm variation_nonneg (variation_le.trans_eq h.symm)
  exact mul_div_cancel₀ _ h.ne'

def scoreAt (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (P : Finset (Pins C))
    (x : BitString n) (w : Pins C) :=
  uncertainty C e p (history C e A P w x) w

def tally (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C))
    (f : Pins C → ℝ) :=
  ∑ x ∈ A, p x ^ 2 * ∑ w ∈ F x, f w * scoreAt C e p A (F x) x w

lemma tally_nonneg {f : Pins C → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ tally C e p A F f := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
  (sum_nonneg fun w _ => mul_nonneg (h w) uncertainty_nonneg)

lemma tally_done (p : BitString n → ℝ) (f : Pins C → ℝ) (hf : ∀ x ∈ A, F x = ∅) :
    tally C e p A F f = 0 := sum_eq_zero fun x hx => by simp [hf x hx]


end QGCT.Quantum.SatTrail
