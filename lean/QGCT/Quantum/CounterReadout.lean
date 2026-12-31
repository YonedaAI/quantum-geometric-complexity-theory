module

public import QGCT.Quantum.CounterPass

/-!
# A three-gate residue comparison
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

def sense (g : Fin k) (v : Bool) : Line signature n k :=
  if v then either (.gate g) (.gate g) else negate (.gate g)

lemma sense_eval (g : Fin k) (v : Bool) (x : BitString n) (p : Fin k → Bool) :
    (sense g v).eval interpretation x p = (p g == v) := by
  cases v <;> simp [sense,Line.eval,either,negate,interpretation]

def finish (p : Program signature n (k+1)) (l : Fin (k+1)) (s : ℕ) :
    Program signature n (k+4) :=
  let p₁ := p.gate (sense l (lowBit s))
  let p₂ := p₁.gate (sense (Fin.last k).castSucc (highBit s))
  p₂.gate (both (.gate (Fin.last (k+1)).castSucc) (.gate (Fin.last (k+2))))

lemma finish_keeps (p : Program signature n (k+1)) (l : Fin (k+1))
    (s : ℕ) (x : BitString n) (g : Fin (k+1)) :
    (finish p l s).eval interpretation x g.castSucc.castSucc.castSucc =
      p.eval interpretation x g := by simp [finish]

theorem finish_last (p : Program signature n (k+1)) (l : Fin (k+1))
    (s : ℕ) (x : BitString n) :
    (finish p l s).eval interpretation x (Fin.last (k+3)) =
      ((p.eval interpretation x l == lowBit s) &&
       (p.eval interpretation x (Fin.last k) == highBit s)) := by
  let p₁ := p.gate (sense l (lowBit s))
  let p₂ := p₁.gate (sense (Fin.last k).castSucc (highBit s))
  rw [finish,Program.eval_gate_last]
  change (p₂.eval interpretation x (Fin.last (k+1)).castSucc &&
    p₂.eval interpretation x (Fin.last (k+2))) = _
  simp [p₂,p₁,sense_eval]

end QGCT.Quantum.Counter
