module

public import QGCT.Quantum.SatTrailWidth

/-!
# Threshold times boundary width controls every requested formula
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

lemma residual_le_local (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) (w : Pins C) :
    residualSize C e A P x w ≤ localSize C e A P x w := by
  unfold residualSize
  split <;> omega

lemma Schedule.term_width (hf : Schedule C e (signals C) t A F) (hx : x ∈ A)
    (hu : localSize C e A (F x) x w ≤ width C e w * t) :
    residualSize C e A (F x) x w ≤ termWidth C e w * t := by
  unfold termWidth
  split
  · rw [one_mul]
    exact hf.small hx ‹_›
  exact (residual_le_local _ _ _ _ _ _).trans hu

lemma Schedule.size_width (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hx : x ∈ A) (w : Pins C) :
    localSize C e A (F x) x w ≤ width C e w * t := by
  induction w using C.program.wire_induction with
  | input i =>
    rw [width]
    exact (least_input hp i _).trans (Nat.le_mul_of_pos_right _ ht)
  | gate g ih =>
    rw [width_gate,sum_mul]
    exact (gate_le hp A (F x) x g).trans (sum_le_sum fun i _ => hf.term_width hx (ih i))

lemma Schedule.width_output (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hx : x ∈ A) :
    outputSize C e A (F x) x ≤ termWidth C e (C.outputs 0) * t :=
  (output_le hp).trans (hf.term_width hx (hf.size_width hp ht hx _))

lemma First.width_bound (hh : First C e t A F w) (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hn : A.Nonempty) :
    least C e w A ≤ width C e w * t := by
  obtain ⟨x,hx⟩ := hn
  have h := hf.size_width hp ht hx w
  rwa [localSize,first_history (hh.minimal x hx)] at h

lemma signed_root {x E : ℝ} {s : ℕ} (h : x^2 ≤ s * E * E) (he : 0 ≤ E) :
    x ≤ Real.sqrt s * E := by
  refine (le_abs_self _).trans ((sq_le_sq.mp ?_).trans_eq
    (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) he)))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),sq E,← mul_assoc]
  exact h

end QGCT.Quantum.SatTrail
