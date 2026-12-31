module

public import QGCT.Quantum.CounterReadout

/-!
# A linear-size shared counter retaining the parity chain
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

def accepts (s : ℕ) (x : BitString n) := decide (count x % 4 = s % 4)

variable [NeZero n]

def counter (n : ℕ) [NeZero n] (s : ℕ) : Circuit signature n 1 :=
  ⟨finish (pass n n) (below n n (digit n n)) s,fun _ => .gate (Fin.last (span n n+3))⟩

lemma count_size (n : ℕ) [NeZero n] (s : ℕ) : (counter n s).size = 9*n+5 := by
  change span n n+4 = 9*n+5
  unfold span
  omega

theorem correct (n : ℕ) [NeZero n] (s : ℕ) :
    (counter n s).Computes interpretation (single (accepts s)) := by
  intro x
  funext j
  exact (finish_last (pass n n) (below n n (digit n n)) s x).trans
    (by rw [pass_low _ le_rfl,pass_high _ le_rfl]; exact compare x s)

def preserve (n : ℕ) [NeZero n] (s : ℕ) (g : Fin (circuit n).size) :
    Fin (counter n s).size := (below n n g).castSucc.castSucc.castSucc

lemma preserve_inj (n : ℕ) [NeZero n] (s : ℕ) : Function.Injective (preserve n s) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val (counter n s).size) e)

theorem preserve_trace (s : ℕ) (x : BitString n) (g : Fin (circuit n).size) :
    (counter n s).program.trace interpretation x (.gate (preserve n s g)) =
      (circuit n).program.trace interpretation x (.gate g) :=
  (finish_keeps (pass n n) (below n n (digit n n)) s x (below n n g)).trans
    (pass_keep x n g)

end QGCT.Quantum.Counter
