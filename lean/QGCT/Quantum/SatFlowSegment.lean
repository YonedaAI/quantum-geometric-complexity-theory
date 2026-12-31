module

public import QGCT.Quantum.SatFlowEntropy
public import QGCT.Quantum.GateWeights

/-!
# Khrapchenko edge bounds between selected shared gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

abbrev Pins (C : Circuit signature L 1) := Wire L C.size

variable {R P : Finset (Pins C)} {v w : Pins C}

def Projection (e : BitString n → BitString L) :=
  ∀ i, (∃ c, ∀ x, e x i = c) ∨ ∃ j, ∀ x, e x i = x j

def inputCost (e : BitString n → BitString L) (i : Fin L) :=
  if ∃ c, ∀ x, e x i = c then 0 else 1

def observe (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Pins C) (x : BitString n) : Bool :=
  C.program.trace interpretation (e x) w

/-- Count only occurrences of variable inputs before encountering an
earlier selected wire. The selection may include gates of any fanout. -/
def cost (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) : Pins C → ℕ
  | .input i => inputCost e i
  | .gate g => ∑ a, let u := (C.program.lines g).wires a
                    if u ∈ R then 0 else cost C e R u
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

lemma input_formula (hp : Projection e) (i : Fin L) :
    ∃ F : Formula signature n, F.leafSize ≤ inputCost e i ∧
      ∀ x, F.eval interpretation x = e x i := by
  unfold inputCost
  split
  · rename_i he
    obtain ⟨c,hc⟩ := he
    exact ⟨.const c,by simp,fun x => (hc x).symm⟩
  rename_i he
  obtain ⟨j,hj⟩ := (hp i).resolve_left he
  exact ⟨.input j,le_rfl,fun x => (hj x).symm⟩

/-- On an arbitrary fiber of the earlier selected values, the next value
is computed by a formula which pays nothing for those earlier values. -/
lemma segment (hp : Projection e)
    (h : ∀ u ∈ R, u.rank < w.rank → ∃ c, ∀ x ∈ A, observe C e u x = c) :
    ∃ F : Formula signature n, F.leafSize ≤ cost C e R w ∧
      ∀ x ∈ A, F.eval interpretation x = observe C e w x := by
  induction w using C.program.wire_induction with
  | input i =>
    obtain ⟨F,hF,he⟩ := input_formula hp i
    exact ⟨F,by rw [cost];exact hF,fun x _ => he x⟩
  | gate g ih =>
    have hf (a) : ∃ F : Formula signature n,
        F.leafSize ≤ (if (C.program.lines g).wires a ∈ R then 0
          else cost C e R ((C.program.lines g).wires a)) ∧
        ∀ x ∈ A, F.eval interpretation x = observe C e ((C.program.lines g).wires a) x := by
      have ht := C.program.rank_lt_of_lines_eq g rfl a
      split
      · rename_i hw
        obtain ⟨c,hc⟩ := h _ hw ht
        exact ⟨.const c,by simp,fun x hx => (hc x hx).symm⟩
      exact ih a (fun u hu hr => h u hu (hr.trans ht))
    choose F hF he using hf
    refine ⟨.gate (C.program.lines g).op F,?_,?_⟩
    · rw [Formula.leafSize_gate,cost]
      exact sum_le_sum fun a _ => hF a
    intro x hx
    rw [Formula.eval_gate,observe,C.program.trace_gate]
    exact congrArg _ (funext fun a => he a x hx)

lemma edges_split (hp : Projection e)
    (h : ∀ u ∈ R, u.rank < w.rank → ∃ c, ∀ x ∈ A, observe C e u x = c) :
    (hammingEdges (A.filter fun x => observe C e w x = true)
      (A.filter fun x => observe C e w x = false)).card^2 ≤
      cost C e R w * (A.filter fun x => observe C e w x = true).card *
        (A.filter fun x => observe C e w x = false).card := by
  obtain ⟨F,hf,he⟩ := segment hp h
  refine le_trans (F.sq_card_hammingEdges_le ?_ ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf))
  · exact fun x hx => (he x (mem_filter.mp hx).1).trans (mem_filter.mp hx).2
  exact fun x hx => (he x (mem_filter.mp hx).1).trans (mem_filter.mp hx).2

end QGCT.Quantum.SatFlow
