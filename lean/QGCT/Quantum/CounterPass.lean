module

public import QGCT.Quantum.CounterStage

/-!
# Both binary digits in a single shared program
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable [NeZero n]

def span (n k : ℕ) := 4*n+1+5*k

def below (n k : ℕ) (g : Fin (4*n+1)) : Fin (span n k+1) :=
  ⟨g.val,by unfold span;omega⟩

def digit (n k : ℕ) : Fin (4*n+1) := ⟨4*min k n,by omega⟩

def pass (n : ℕ) [NeZero n] : (k : ℕ) → Program signature n (span n k+1)
  | 0 => (chain n n).gate ⟨.const false,fun i => i.elim0⟩
  | k+1 => advance (pass n k) (below n k (digit n k)) (Fin.ofNat n k)

lemma pass_keep (x : BitString n) (k : ℕ) (g : Fin (4*n+1)) :
    (pass n k).eval interpretation x (below n k g) = (chain n n).eval interpretation x g := by
  induction k with
  | zero => exact Program.eval_gate_castSucc _ _ _ _ _
  | succ k ih =>
    exact (kept (pass n k) (below n k (digit n k)) (Fin.ofNat n k) x (below n k g)).trans ih

lemma pass_low (x : BitString n) (hk : k ≤ n) :
    (pass n k).eval interpretation x (below n k (digit n k)) = scan x k := by
  rw [pass_keep,show digit n k = ⟨4*k,by omega⟩ from Fin.ext (congrArg (4*·) (min_eq_left hk))]
  exact chain_keeps x hk

lemma pass_high (x : BitString n) (hk : k ≤ n) :
    (pass n k).eval interpretation x (Fin.last (span n k)) = high x k := by
  induction k with
  | zero => exact Program.eval_gate_last (chain n n) ⟨.const false,fun i => i.elim0⟩ interpretation x
  | succ k ih =>
    have h : k ≤ n := by omega
    exact (last (pass n k) (below n k (digit n k)) (Fin.ofNat n k) x).trans
      (by rw [ih h,pass_low _ h,high])

end QGCT.Quantum.Counter
