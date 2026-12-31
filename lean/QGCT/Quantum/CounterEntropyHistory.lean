module

public import QGCT.Quantum.CounterEntropyUpdate

/-!
# The actual counter retains every intermediate parity gate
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

variable [NeZero n]

def prior (i : Fin n) (x : BitString n) := scan x i.val

def bit (i : Fin n) (x : BitString n) := x i

lemma current (i : Fin n) : Fin.ofNat n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma present (i : Fin n) (b : Bool) (hi : i.val < k) :
    Seen (chain n k) (bond b (prior i) (bit i)) (prior i) (bit i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [chain]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
    · subst k
      rw [current]
      exact update _ _ (fun x => chain_last x i.val) b
    exact Seen.stage _ _ (ih e)

lemma Seen.pass (h : Seen (chain n n) F P Q) (k : ℕ) :
    Seen (Counter.pass n k) F P Q := by
  induction k with
  | zero => exact h.extend _
  | succ k ih => exact Seen.advance _ _ _ ih

theorem internal (s : ℕ) (i : Fin n) (b : Bool) :
    Seen (Counter.counter n s).program (bond b (prior i) (bit i)) (prior i) (bit i) :=
  Seen.finish _ _ _ ((present i b i.isLt).pass n)


end QGCT.Quantum.CounterEntropy
