module

public import QGCT.Quantum.SatTrailTradeoff

/-!
# Distinct raw and shared occurrences at the boundary of each gate segment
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

/-- Count leaves up to the first earlier shared gate. At such a gate
the boundary counts one occurrence, regardless of its own complexity. -/
def width (C : Circuit signature L 1) (e : BitString n → BitString L) : Pins C → ℕ
  | .input i => inputCost e i
  | .gate g => ∑ a, let u := (C.program.lines g).wires a
                    if u ∈ signals C then 1 else width C e u
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

def termWidth (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Pins C) := if w ∈ signals C then 1 else width C e w

lemma width_gate (C : Circuit signature L 1) (e : BitString n → BitString L) (g : Fin C.size) :
    width C e (.gate g) =
      ∑ a, termWidth C e ((C.program.lines g).wires a) := by rw [width]; rfl

lemma no_input (C : Circuit signature L 1) (i : Fin L) : Wire.input i ∉ signals C := by
  simp [signals]

theorem width_bound (C : Circuit signature L 1) (e : BitString n → BitString L) :
    (∑ w ∈ signals C, width C e w) + termWidth C e (C.outputs 0) ≤ 2*C.size+1 := by
  let b := termWidth C e
  have he : reads C e + (∑ g, uses C (.gate g) * b (.gate g)) =
      (∑ g, width C e (.gate g)) + b (C.outputs 0) := by
    have hh (i : Fin L) : b (.input i) = inputCost e i := by
      rw [show b = termWidth C e from rfl,termWidth,ite_eq_right (no_input C i),width]
    have ht := sum_uses C b
    simp only [hh] at ht
    rw [reads,ht]
    exact congrArg (· + b (C.outputs 0)) (sum_congr rfl fun g _ => (width_gate C e g).symm)
  have hg : (∑ g, uses C (.gate g) * b (.gate g)) +
      (∑ w ∈ signals C, width C e w) ≤
      (∑ g, uses C (.gate g)) + (∑ g, width C e (.gate g)) := by
    rw [selected_cost (no_input C),← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    by_cases h : Wire.gate g ∈ signals C
    · simp [b,termWidth,h]
    have hu : uses C (.gate g) ≤ 1 := by
      by_contra! hn
      exact h (mem_image_of_mem _ ((mem_shared _).mpr hn))
    rw [ite_eq_right h,add_zero,show b (.gate g) = width C e (.gate g) from ite_eq_right h]
    exact (Nat.mul_le_mul_right _ hu).trans (by rw [one_mul];omega)
  have hh := slots C e
  change _ + b (C.outputs 0) ≤ _
  omega


end QGCT.Quantum.SatTrail
