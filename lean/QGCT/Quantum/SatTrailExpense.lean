module

public import QGCT.Quantum.SatTrailStep

/-!
# Exact conditional formula costs along a path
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

variable {a : Bool}

def spent (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) :=
  (∑ w ∈ P, localSize C e A P x w) + outputSize C e A P x

def expense (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  ∑ x ∈ A, p x ^ 2 * spent C e A (F x) x

lemma expense_nonneg : 0 ≤ expense C e p A F :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma expense_done (p : BitString n → ℝ) (hf : ∀ x ∈ A, F x = ∅) :
    expense C e p A F = least C e (C.outputs 0) A * energy p A := by
  rw [expense,mul_comm,energy,sum_mul]
  exact sum_congr rfl fun x hx => by simp [hf x hx,spent,outputSize,finalCell]

lemma First.spent_step (hw : First C e t A F w) (hx : x ∈ side C e A w a) :
    spent C e A (F x) x =
      spent C e (side C e A w a) (rest F w x) x + least C e w A := by
  have ha := (side_eq hx).1
  have hc := hw.chosen x ha
  have he : (∑ v ∈ (F x).erase w, localSize C e A (F x) x v) =
      ∑ v ∈ (F x).erase w, localSize C e (side C e A w a) ((F x).erase w) x v := by
    exact sum_congr rfl fun u hu => by
      rw [localSize,localSize,history_step hx hc (hw.strict ha hu)]
  have hh : localSize C e A (F x) x w = least C e w A := by
    rw [localSize,first_history (hw.minimal x ha)]
  rw [spent,spent,outputSize,outputSize,rest,final_step hx hc,← sum_erase_add _ _ hc,he,hh]
  omega

lemma sides (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (w : Pins C) :
    side C e A w true ∪ side C e A w false = A ∧
    Disjoint (side C e A w true) (side C e A w false) := by
  refine ⟨halves _ _,disjoint_left.mpr fun x hx hy => ?_⟩
  exact Bool.false_ne_true ((side_eq hy).2.symm.trans (side_eq hx).2)

lemma First.expense_step (hw : First C e t A F w) (p : BitString n → ℝ) :
    expense C e p A F = expense C e p (side C e A w true) (rest F w) +
      expense C e p (side C e A w false) (rest F w) + least C e w A * energy p A := by
  obtain ⟨he,hd⟩ := sides C e A w
  have h (a) :
      ∑ x ∈ side C e A w a, p x ^ 2 * spent C e A (F x) x =
        expense C e p (side C e A w a) (rest F w) + least C e w A * energy p (side C e A w a) := by
    rw [expense,mul_comm (least C e w A:ℝ),energy,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun x hx => by rw [hw.spent_step hx,Nat.cast_add,mul_add]
  have hh : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  rw [expense]
  conv_lhs => arg 1; rw [← he]
  rw [sum_union hd,h,h,hh]
  ring


end QGCT.Quantum.SatTrail
