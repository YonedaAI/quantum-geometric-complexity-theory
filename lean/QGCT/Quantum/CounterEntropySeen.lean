module

public import QGCT.Quantum.NonlinearShannon
public import QGCT.Quantum.CounterObstruction

/-!
# Program witnesses recording the actual operands of a gate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {p : Program signature n k}
    {F P Q : BitString n → Bool}

def Parents (p : Program signature n k) (l : Line signature n k)
    (P Q : BitString n → Bool) :=
  ∀ a, (∀ x, p.trace interpretation x (l.wires a) = P x) ∨
    (∀ x, p.trace interpretation x (l.wires a) = Q x)

def Seen (p : Program signature n k) (F P Q : BitString n → Bool) :=
  ∃ g, (∀ x, p.eval interpretation x g = F x) ∧ Parents p (p.lines g) P Q

lemma Parents.extend {l : Line signature n k} (h : Parents p l P Q)
    (line : Line signature n k) :
    Parents (p.gate line) (l.mapWires Wire.Renaming.castSucc) P Q := by
  intro a
  change (∀ x, (p.gate line).trace interpretation x (l.wires a).castSucc = P x) ∨
    (∀ x, (p.gate line).trace interpretation x (l.wires a).castSucc = Q x)
  simpa only [Program.trace_gate_castSucc] using h a

lemma Seen.extend (h : Seen p F P Q) (line : Line signature n k) :
    Seen (p.gate line) F P Q := by
  obtain ⟨g,hg,hp⟩ := h
  refine ⟨g.castSucc,fun x => (Program.eval_gate_castSucc _ _ _ _ _).trans (hg x),?_⟩
  rw [Program.lines_gate_castSucc]
  exact hp.extend line

lemma Seen.last (line : Line signature n k) (hl : Parents p line P Q)
    (he : ∀ x, line.eval interpretation x (p.eval interpretation x) = F x) :
    Seen (p.gate line) F P Q := by
  refine ⟨Fin.last k,fun x => (Program.eval_gate_last _ _ _ _).trans (he x),?_⟩
  rw [Program.lines_gate_last]
  exact hl.extend line

lemma Seen.stage (p : Program signature n (k+1)) (i : Fin n) (h : Seen p F P Q) :
    Seen (Parity.stage p i) F P Q :=
  (((h.extend _).extend _).extend _).extend _

lemma Seen.advance (p : Program signature n (k+1)) (l : Fin (k+1)) (i : Fin n)
    (h : Seen p F P Q) : Seen (Counter.advance p l i) F P Q :=
  ((((h.extend _).extend _).extend _).extend _).extend _

lemma Seen.finish (p : Program signature n (k+1)) (l : Fin (k+1)) (s : ℕ)
    (h : Seen p F P Q) : Seen (Counter.finish p l s) F P Q :=
  ((h.extend _).extend _).extend _


end QGCT.Quantum.CounterEntropy
