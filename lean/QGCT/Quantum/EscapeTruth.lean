module

public import QGCT.Quantum.SurplusBinary

/-!
# Two simultaneous readings of the same Boolean control

The two columns u≤v and w≤t may come from different wires and can depend on earlier gates. The shared control can be chosen separately on the two inputs so that both readers agree across the inputs, while preserving the common value prescribed for the earlier reader.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

variable {n k : ℕ} {C : Circuit signature n 1} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

/-- A common value that permits later adjustment of the control.
When the two operations agree, simply force them both. Otherwise
take the lower input for AND and the upper input for OR. -/
def required (b c u v : Bool) : Bool :=
  if b = c then b else if b then v else u

lemma first {u v : Bool} (b c : Bool) (h : u ≤ v) :
    ∃ a d, logic b a u = required b c u v ∧ logic b d v = required b c u v := by
  cases u <;> cases v <;> cases b <;> cases c <;> revert h <;> decide

lemma both {u v w t : Bool} (b c : Bool) (h : u ≤ v) (k : w ≤ t) :
    ∃ a d, logic b a u = required b c u v ∧ logic b d v = required b c u v ∧
      logic c a w = logic c d t := by
  cases u <;> cases v <;> cases w <;> cases t <;>
    cases b <;> cases c <;> revert h k <;> decide

lemma ordered {u v w t : Bool} (b : Bool) (h : u ≤ v) (k : w ≤ t) :
    logic b u w ≤ logic b v t := by
  cases u <;> cases v <;> cases w <;> cases t <;> cases b <;> revert h k <;> decide

abbrev sig (C : Circuit signature n 1) (g : Fin C.size) (x : BitString n) :=
  traceAt C x (.gate g)

lemma mono_gate (hb : Binary C g) (ha : ∀ w ∈ args C g, traceAt C x w ≤ traceAt C y w) :
    sig C g x ≤ sig C g y := by
  let s : Fin (signature.Arity (C.program.lines g).op) := ⟨0,hb.pos⟩
  obtain ⟨v,e⟩ := hb.pair (mem_image_of_mem (C.program.lines g).wires (mem_univ s))
  unfold sig
  rw [e.eval,e.eval]
  exact ordered _ (ha _ e.left) (ha _ e.right)

lemma congr_gate (ha : ∀ w ∈ args C g, traceAt C x w = traceAt C y w) :
    sig C g x = sig C g y := by
  unfold sig
  rw [trace_gate,trace_gate]
  unfold Surplus.read
  congr 1
  funext a
  exact ha _ (mem_image_of_mem _ (mem_univ a))

end QGCT.Quantum.Escape
