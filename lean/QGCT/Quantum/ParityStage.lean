module

public import QGCT.Quantum.PulseLog

/-!
# A four-gate prefix parity stage in the De Morgan basis
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

def both (x y : Wire n k) : Line signature n k :=
  ⟨.and,fun j => if j.val = 0 then x else y⟩

def either (x y : Wire n k) : Line signature n k :=
  ⟨.or,fun j => if j.val = 0 then x else y⟩

def negate (x : Wire n k) : Line signature n k := ⟨.not,fun _ => x⟩

def stage (p : Program signature n (k+1)) (i : Fin n) : Program signature n (k+5) :=
  let w : Wire n (k+1) := .gate (Fin.last k)
  let p₁ := p.gate (either w (.input i))
  let p₂ := p₁.gate (both (.gate (Fin.last k).castSucc) (.input i))
  let p₃ := p₂.gate (negate (.gate (Fin.last (k+2))))
  p₃.gate (both (.gate (Fin.last (k+1)).castSucc.castSucc) (.gate (Fin.last (k+3))))

theorem stage_keep (p : Program signature n (k+1)) (i : Fin n) (x : BitString n) (g : Fin (k+1)) :
    (stage p i).eval interpretation x g.castSucc.castSucc.castSucc.castSucc =
      p.eval interpretation x g := by simp [stage]

private lemma xor_formula (a b : Bool) : ((a || b) && !(a && b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem stage_last (p : Program signature n (k+1)) (i : Fin n) (x : BitString n) :
    (stage p i).eval interpretation x (Fin.last (k+4)) =
      (p.eval interpretation x (Fin.last k) ^^ x i) := by
  rw [← xor_formula]
  simp [stage,Program.eval_gate_last,Line.eval,both,either,negate,interpretation]

end QGCT.Quantum.Parity
