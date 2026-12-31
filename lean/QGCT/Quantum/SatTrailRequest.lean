module

public import QGCT.Quantum.SatTrailMean

/-!
# Joint measurements chosen by the surviving gate history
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

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}

/-- On-demand readout on a path. The measurement family is free to
depend on all earlier true replies and the requested gate. -/
def Responsive (C : Circuit signature L 1) (e : BitString n → BitString L)
    (f : Pins C → BitString n → K) (A : Finset (BitString n))
    (F : BitString n → Finset (Pins C)) :=
  ∀ x ∈ A, ∀ w ∈ F x, ∀ y ∈ history C e A (F x) w x, f w x = f w y

lemma First.fixed (hw : First C e t A F w) {f : Pins C → BitString n → K}
    (hc : Responsive C e f A F) :
    ∃ j, ∀ x ∈ A, f w x = j := by
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨f w 0,by simp [h]⟩
  refine ⟨f w x,fun y hy => hc y hy w (hw.chosen _ hy) x ?_⟩
  rwa [first_history (hw.minimal y hy)]

lemma First.responds (hw : First C e t A F w) {f : Pins C → BitString n → K}
    (hc : Responsive C e f A F) (a : Bool) :
    Responsive C e f (side C e A w a) (rest F w) := by
  intro x hx u hu y hy
  have ha := (side_eq hx).1
  rw [rest,history_step hx (hw.chosen x ha) (hw.strict ha hu)] at hy
  exact hc x ha u (mem_erase.mp hu).2 y hy

def missed (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  levy C p (deficit C e ρ decoder (1/3) (2/3)) A F

lemma missed_nonneg : 0 ≤ missed C e ρ decoder p A F :=
  levy_nonneg fun _ _ => le_max_left _ _

def supply (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  energy p A + 18 * Real.log 2 * chi ρ p A + 24 * missed C e ρ decoder p A F

lemma supply_floor (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    energy p A ≤ supply C e ρ decoder p A F :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (chi_nonneg hρ _ _)))
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) missed_nonneg))


end QGCT.Quantum.SatTrail
