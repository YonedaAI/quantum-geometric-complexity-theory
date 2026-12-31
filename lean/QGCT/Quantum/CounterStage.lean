module

public import QGCT.Quantum.CounterBits

/-!
# A second prefix pass records the next bit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

/-- First compute the carry from the lower prefix bit, then
exclusive-or it with the current upper bit. -/
def advance (p : Program signature n (k+1)) (l : Fin (k+1)) (i : Fin n) :
    Program signature n (k+6) :=
  let p₁ := p.gate (both (.gate l) (.input i))
  let p₂ := p₁.gate (either (.gate (Fin.last k).castSucc) (.gate (Fin.last (k+1))))
  let p₃ := p₂.gate (both (.gate (Fin.last k).castSucc.castSucc)
    (.gate (Fin.last (k+1)).castSucc))
  let p₄ := p₃.gate (negate (.gate (Fin.last (k+3))))
  p₄.gate (both (.gate (Fin.last (k+2)).castSucc.castSucc) (.gate (Fin.last (k+4))))

lemma kept (p : Program signature n (k+1)) (l : Fin (k+1)) (i : Fin n)
    (x : BitString n) (g : Fin (k+1)) :
    (advance p l i).eval interpretation x g.castSucc.castSucc.castSucc.castSucc.castSucc =
      p.eval interpretation x g := by simp [advance]

private lemma xor_formula (a b : Bool) : ((a || b) && !(a && b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

lemma last (p : Program signature n (k+1)) (l : Fin (k+1)) (i : Fin n)
    (x : BitString n) :
    (advance p l i).eval interpretation x (Fin.last (k+5)) =
      (p.eval interpretation x (Fin.last k) ^^ (p.eval interpretation x l && x i)) := by
  rw [← xor_formula]
  simp [advance,Program.eval_gate_last,Line.eval,both,either,negate,interpretation]

end QGCT.Quantum.Counter
