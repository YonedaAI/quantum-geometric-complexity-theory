module

public import QGCT.Cycles.SatCloudLiteralCount

/-!
# An invertible ten-step count for the outer formula frames

Over the two-element field the boundary-corrected sequence satisfies
F(k+10) = F(k+8) + F(k+1) + F(k). Its eighth term is one. Every ten
consecutive lengths therefore contain an odd count.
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

def seq (n : ℕ) := pending accept 0 n

theorem pending_rec (l n : ℕ) :
    pending accept (l+5) n = pending accept (l+4) n + pending accept l n := by
  induction n using Nat.twoStepInduction generalizing l with
  | zero => rw [pending_zero,pending_zero,pending_zero,accept_recurrence]
  | one => rw [pending_one,pending_one,pending_one,zero_add]
  | more n ih _ =>
    rw [pending_step,pending_step,pending_step,accept_recurrence,add_mul,ih (l+1)]
    ac_rfl

theorem advance (n : ℕ) : seq (n+8) = pending accept 4 n := by
  unfold seq
  rw [pending_step,accept_zero,zero_mul,zero_add,pending_step,accept_one,zero_mul,zero_add,
    pending_step,accept_two,zero_mul,zero_add,pending_step,accept_three,zero_mul,zero_add]

theorem seq_eight : seq 8 = 1 := by rw [advance 0,pending_zero,accept_four]

theorem seq_recurrence (n : ℕ) :
    seq (n+10) = seq (n+8) + seq (n+1) + seq n := by
  rw [advance (n+2),pending_step,accept_four,one_mul,stream_succ,pending_rec 0,advance n]
  unfold seq
  ac_rfl

theorem window (n : ℕ) : ∃ k, n ≤ k ∧ k < n+10 ∧ seq k = 1 := by
  induction n with
  | zero => exact ⟨8,by decide,by decide,seq_eight⟩
  | succ n ih =>
    obtain ⟨k,hk,hu,he⟩ := ih
    by_cases h : n+1 ≤ k
    · exact ⟨k,h,by omega,he⟩
    have : k = n := by omega
    subst k
    by_cases ha : seq (n+1) = true
    · exact ⟨n+1,le_rfl,by omega,ha⟩
    by_cases hb : seq (n+8) = true
    · exact ⟨n+8,by omega,by omega,hb⟩
    exact ⟨n+10,by omega,by omega,by
      rw [seq_recurrence,he,Bool.eq_false_iff.mpr ha,Bool.eq_false_iff.mpr hb];rfl⟩

theorem odd_suffix (n : ℕ) (hn : 10 ≤ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ n ≤ k+9 ∧ total k (packed accept) = 1 := by
  obtain ⟨k,hk,hu,he⟩ := window (n-9)
  refine ⟨k,by omega,by omega,by omega,?_⟩
  cases k with
  | zero => omega
  | succ k => exact (stream_succ accept k).trans he

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
