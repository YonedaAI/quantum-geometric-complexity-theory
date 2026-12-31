module

public import QGCT.Quantum.UniversalPreserve

/-!
# Lifting wire reads through a program extension
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

open QGCT.Quantum.Parity

variable {w : Wire n k}

def Used (p : Program signature n k) (w : Wire n k) :=
  ∃ g, ∃ a, (p.lines g).wires a = w

lemma Used.next (h : Used p w) (line : Line signature n k) :
    Used (p.gate line) w.castSucc := by
  obtain ⟨g,a,rfl⟩ := h
  refine ⟨g.castSucc,?_⟩
  rw [Program.lines_gate_castSucc]
  exact ⟨a,rfl⟩

lemma Used.last (p : Program signature n k) (line : Line signature n k)
    (a : Fin (signature.Arity line.op)) :
    Used (p.gate line) (line.wires a).castSucc := by
  refine ⟨Fin.last k,?_⟩
  rw [Program.lines_gate_last]
  exact ⟨a,rfl⟩

def Covered (p : Program signature n k) (w : Wire n k) (s : ℕ) :=
  ∀ g : Fin k, s ≤ g.val → Wire.gate g = w ∨ Used p (.gate g)

/-- Append w AND (w OR g). This preserves the value of w and
introduces a path from g to the new output. -/
def attach (p : Program signature n k) (w : Wire n k) (g : Fin k) :=
  (p.gate (either w (.gate g))).gate (both w.castSucc (.gate (Fin.last k)))

lemma attach_eval (p : Program signature n k) (w : Wire n k) (g : Fin k) (x : BitString n) :
    (attach p w g).eval interpretation x (Fin.last (k+1)) = p.trace interpretation x w := by
  let q := p.gate (either w (.gate g))
  have h : q.eval interpretation x (Fin.last k) =
      (p.trace interpretation x w || p.eval interpretation x g) :=
    Program.eval_gate_last _ _ _ _
  unfold attach
  rw [Program.eval_gate_last]
  change (q.trace interpretation x w.castSucc && q.eval interpretation x (Fin.last k)) = _
  rw [h]
  unfold q
  rw [Program.trace_gate_castSucc]
  cases p.trace interpretation x w <;> rfl


end QGCT.Quantum.Universal
