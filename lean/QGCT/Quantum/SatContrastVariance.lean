module

public import QGCT.Quantum.SatContrastAccounting

/-!
# The squared conditional score gives an exact split charge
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

def squares (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  levy C p (fun u x => scoreAt C e p A (F x) x u ^ 2) A F

lemma squares_step (hw : First C e t A F w) (p : BitString n → ℝ) :
    squares C e p A F = squares C e p (side C e A w true) (rest F w) +
      squares C e p (side C e A w false) (rest F w) +
        energy p A * uncertainty C e p A w ^ 2 := by
  let f := fun v x => scoreAt C e p A (F x) x v ^ 2
  have hs (a) : levy C p f (side C e A w a) (rest F w) =
      squares C e p (side C e A w a) (rest F w) := by
    refine sum_congr rfl fun x hx => congrArg _ (sum_congr rfl fun u hu => ?_)
    have ha := (side_eq hx).1
    simp only [f,scoreAt,rest,history_step hx (hw.chosen x ha) (hw.strict ha hu)]
  unfold squares
  rw [hw.levy_step]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs true) (hs false)) ?_
  rw [energy,sum_mul]
  exact sum_congr rfl fun x hx => by rw [scoreAt,first_history (hw.minimal x hx)]

theorem exact_reserve (C : Circuit signature L 1) (e : BitString n → BitString L)
    (t : ℕ) (p : BitString n → ℝ) :
    Reserve C e t p (fun _ _ => True) (fun A F => energy p A + squares C e p A F) where
  floor _ := le_add_of_nonneg_right (levy_nonneg fun _ _ => sq_nonneg _)
  next := by
    intro A F w _ hw
    refine ⟨fun _ => trivial,?_⟩
    obtain ⟨he,hd⟩ := sides C e A w
    have ht : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
      (congrArg (energy p) he).symm.trans (energy_join p hd)
    dsimp only
    rw [squares_step hw]
    have hn := mul_nonneg (energy_nonneg p A) (sq_nonneg (uncertainty C e p A w))
    constructor
    · linarith only [ht,hn]
    rw [← SatTrail.variation_sq C e,← variation_eq,mul_pow]
    linarith only [congrArg (energy p A * ·) ht]


end QGCT.Quantum.SatContrast
