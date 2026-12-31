module

public import QGCT.Consistency.Accounts

/-!
# A two-bit terminator for records of arbitrary length

Use the binary prefixes 00, 01 and 10 to carry a trit and leave
11 for the end marker. Every record determines exactly where
the next stage begins, independently of the suffix content.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


abbrev Chunk (n : ℕ) := Fin 3 × BitString n

def trit (a : Fin 3) : Word := [decide (a = 2),decide (a = 1)]

theorem trit_injective : Function.Injective trit := by
  unfold Function.Injective
  decide

theorem trit_ne (a : Fin 3) : trit a ≠ [true,true] := by
  revert a
  decide

def chunks {n : ℕ} : List (Chunk n) → Word
  | [] => [true,true]
  | (a,u)::s => trit a ++ (List.ofFn u ++ chunks s)

theorem chunks_length (s : List (Chunk n)) :
    (chunks s).length = 2 + (n+2)*s.length := by
  induction s with
  | nil => simp [chunks]
  | cons a s ih =>
    obtain ⟨a,u⟩ := a
    rw [chunks,List.length_append,List.length_append,List.length_ofFn,List.length_cons,ih,
      show (trit a).length = 2 by rfl,Nat.mul_succ]
    omega

theorem chunks_eq (s v : List (Chunk n)) (he : chunks s ++ x = chunks v ++ y) :
    s = v ∧ x = y := by
  induction s generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,List.append_cancel_left he⟩
    | cons a v =>
      obtain ⟨a,u⟩ := a
      rw [chunks,chunks,List.append_assoc] at he
      exact False.elim (trit_ne a (List.append_inj_left he.symm rfl))
  | cons a s ih =>
    obtain ⟨a,u⟩ := a
    cases v with
    | nil =>
      rw [chunks,chunks,List.append_assoc] at he
      exact False.elim (trit_ne a (List.append_inj_left he rfl))
    | cons c v =>
      obtain ⟨c,z⟩ := c
      simp only [chunks,List.append_assoc] at he
      have hac := trit_injective (List.append_inj_left he rfl)
      have hu := List.append_inj_right he rfl
      have huz := List.ofFn_injective (List.append_inj_left hu (by simp))
      obtain ⟨rfl,hx⟩ := ih v (List.append_inj_right hu (by simp))
      exact ⟨by rw [hac,huz],hx⟩

end QGCT.Consistency.Stack
