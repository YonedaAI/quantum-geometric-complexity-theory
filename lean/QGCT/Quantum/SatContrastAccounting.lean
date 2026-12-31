module

public import QGCT.Quantum.SatContrastSplit

/-!
# A joint trace-distance budget for all adaptive requests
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

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}

def distinguish (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) (u : Pins C) (x : BitString n) :=
  contrast C e ρ p (history C e A (F x) u x) u

def impact (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  levy C p (fun u x => (scoreAt C e p A (F x) x u * distinguish C e ρ p A F u x)^2) A F

lemma step (hw : First C e t A F w) (ρ : BitString n → Matrix H H ℂ) (p : BitString n → ℝ) :
    impact C e ρ p A F = impact C e ρ p (side C e A w true) (rest F w) +
      impact C e ρ p (side C e A w false) (rest F w) +
        energy p A * (uncertainty C e p A w * contrast C e ρ p A w)^2 := by
  let f := fun v x => (scoreAt C e p A (F x) x v * distinguish C e ρ p A F v x)^2
  have hs (a) : levy C p f (side C e A w a) (rest F w) =
      impact C e ρ p (side C e A w a) (rest F w) := by
    refine sum_congr rfl fun x hx => congrArg _ (sum_congr rfl fun u hu => ?_)
    have ha := (side_eq hx).1
    simp only [f,scoreAt,distinguish,rest,history_step hx (hw.chosen x ha) (hw.strict ha hu)]
  unfold impact
  rw [hw.levy_step]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs true) (hs false)) ?_
  rw [energy,sum_mul]
  exact sum_congr rfl fun x hx => by
    rw [scoreAt,distinguish,first_history (hw.minimal x hx)]

/-- A single mixed ensemble covers every chosen gate, even though
each contrast is evaluated on states conditional on its own history. -/
theorem joint (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (p : BitString n → ℝ) :
    impact C e ρ p A F ≤ 2 * Real.log 2 * chi ρ p A := by
  refine hf.cells (Q:=fun A F => impact C e ρ p A F ≤ 2 * Real.log 2 * chi ρ p A) hp ht ?_ ?_
  · intro B T _ he
    have h : impact C e ρ p B T = 0 := sum_eq_zero fun x hx => by rw [he _ hx,sum_empty,mul_zero]
    rw [h]
    exact mul_nonneg (by positivity) (chi_nonneg hρ _ _)
  intro B T w _ _ hw ih
  rw [step hw]
  exact (add_le_add (add_le_add (ih true) (ih false)) (local_bound C e hρ p B w)).trans_eq (by ring)


end QGCT.Quantum.SatContrast
