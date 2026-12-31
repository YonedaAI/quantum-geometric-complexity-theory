module

public import QGCT.Cycles.SatCloudParityFold

/-!
# Parity of the address-free literals and clauses

After pairing every present first address bit, surviving literals
have empty names. Their unrestricted and negative counts are supported
respectively in lengths {0} and {0,2} over the two-element field.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

def bare (w : Word) := decide (undelimit w = [])
def negative (w : Word) := bare w && !(lit w).2
def accept (x : Word) := packed bare x + packed negative x

theorem bare_zero : total 0 bare = 1 := by rw [total_zero];rfl

theorem bare_succ (n : ℕ) : total (n+1) bare = 0 := by
  cases n with
  | zero => rw [total_cons,total_zero,total_zero];rfl
  | succ n =>
    rw [total_cons,total_cons n (fun x => bare (true::x))]
    simp only [bare,undelimit_false_cons,undelimit_true_cons_cons,List.cons_ne_nil,
      decide_false,decide_true,total_constant]
    simp [total,show false = (0 : Bool) from rfl]

theorem neg_zero : total 0 negative = 1 := by rw [total_zero];rfl

theorem neg_one : total 1 negative = 0 := by rw [total_cons,total_zero,total_zero];rfl

theorem neg_pair (n : ℕ) : total (n+2) negative = total n (fun _ => true) := by
  rw [total_cons,total_cons n,total_cons n]
  have ha (x : Word) : negative (false::false::x) = true := rfl
  have hb (x : Word) : negative (false::true::x) = false := rfl
  have hc (x : Word) (b : Bool) : negative (true::b::x) = false := rfl
  simp only [ha,hb,hc,BooleanRing.add_self,add_zero]
  simp [total,show false = (0 : Bool) from rfl]

theorem neg_two : total 2 negative = 1 := by rw [neg_pair 0,total_zero];rfl

theorem neg_more (n : ℕ) : total (n+3) negative = 0 := by rw [neg_pair,total_constant]

theorem pending_empty {g : Word → Bool} (l n : ℕ)
    (h : ∀ k, l ≤ k → total k g = 0) : pending g l n = 0 := by
  induction n using Nat.twoStepInduction generalizing l with
  | zero => rw [pending_zero,h l le_rfl]
  | one => rw [pending_one]
  | more n ih _ =>
    rw [pending_step,h l le_rfl,zero_mul,zero_add]
    exact ih _ fun k hk => h k (by omega)

theorem bare_pending (n : ℕ) : pending bare 1 n = 0 :=
  pending_empty 1 n (fun k hk => by cases k with
    | zero => omega
    | succ k => exact bare_succ _)

theorem neg_pending (n : ℕ) : pending negative 3 n = 0 := by
  refine pending_empty 3 n ?_
  intro k hk
  rw [show k=k-3+3 by omega]
  exact neg_more _

theorem bare_stream (n : ℕ) : stream bare (n+1) = 0 := by
  induction n with
  | zero => rw [stream_succ,pending_one]
  | succ n ih => rw [stream_succ,pending_step,bare_zero,bare_pending,ih,one_mul,add_zero]

theorem neg_advance (n : ℕ) :
    stream negative (n+2) = stream negative (n+1) + pending negative 1 n := by
  rw [stream_succ,pending_step,neg_zero,one_mul]

theorem accept_zero : total 0 accept = 0 := by
  unfold accept
  rw [total_add]
  change stream bare 0 + stream negative 0 = _
  rw [stream_zero,stream_zero,BooleanRing.add_self]

theorem accept_succ (n : ℕ) : total (n+1) accept = stream negative (n+1) := by
  unfold accept
  rw [total_add]
  exact (congrArg (· + stream negative (n+1)) (bare_stream n)).trans (zero_add _)

theorem accept_one : total 1 accept = 0 := by rw [accept_succ,stream_succ,pending_one]

theorem accept_two : total 2 accept = 0 := by
  rw [accept_succ,neg_advance,stream_succ,pending_one,pending_zero,neg_one,zero_add]

theorem accept_three : total 3 accept = 0 := by
  rw [accept_succ,neg_advance,← accept_succ,accept_two,pending_one,zero_add]

theorem accept_four : total 4 accept = 1 := by
  rw [accept_succ,neg_advance,← accept_succ,accept_three,pending_step,neg_one,
    zero_mul,pending_zero,neg_two,zero_add,zero_add]

theorem accept_recurrence (n : ℕ) :
    total (n+5) accept = total (n+4) accept + total n accept := by
  rw [accept_succ,accept_succ,neg_advance,pending_step,neg_one,zero_mul,zero_add]
  congr 1
  cases n with
  | zero => rw [pending_one,accept_zero]
  | succ n => rw [pending_step,neg_two,one_mul,neg_pending,add_zero,accept_succ]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
