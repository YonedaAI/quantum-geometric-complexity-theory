module

public import QGCT.Consistency.FixedEvaluation
public import Mathlib.Computability.DFA

/-!
# Finite-state tests lifted through the actual frame decoder

If a test of a word has q states, checking all framed words in
the given binary input uses 2q+2 states. A final incomplete tag
has precisely the behavior of the Cslib decoder.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Benchmark

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

open QGCT.Consistency.LocalBits

variable {F : Set Word} {tag : BitString r}


variable {α : Type}

structure Meter (α : Type) where
  start : α
  step : α → Bool → α
  result : α → Bool

def Meter.fromState (A : Meter α) (s : α) (x : Word) : Bool := A.result (x.foldl A.step s)

def Meter.eval (A : Meter α) (x : Word) := A.fromState A.start x

def Meter.dfa (A : Meter α) : DFA Bool α :=
  ⟨A.step,A.start,{s | A.result s = true}⟩

def Meter.flip (A : Meter α) : Meter α := {A with result := fun s => !(A.result s)}

theorem Meter.flip_eval (A : Meter α) (x : Word) : A.flip.eval x = !(A.eval x) := rfl

abbrev Batch (α : Type) := Option (Option (Bool × α))

def endOfFrame (A : Meter α) (s : α) : Batch α :=
  if A.result s then some none else none

def pass (A : Meter α) : Batch α → Bool → Batch α
  | none,_ => none
  | some none,false => endOfFrame A A.start
  | some none,true => some (some (true,A.start))
  | some (some (true,s)),b => some (some (false,A.step s b))
  | some (some (false,s)),false => endOfFrame A s
  | some (some (false,s)),true => some (some (true,s))

def finalState (A : Meter α) : Batch α → Bool
  | none => false
  | some none => true
  | some (some (_,s)) => A.result s

def Meter.batch (A : Meter α) : Meter (Batch α) :=
  ⟨some none,pass A,finalState A⟩

theorem Meter.rejected (A : Meter α) (x : Word) : A.batch.fromState none x = false := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Meter.current (A : Meter α) (s : α) (x : Word) :
    A.batch.fromState (some (some (false,s))) x =
      (A.fromState s (undelimit x) && A.batch.eval (dropDelimited x)) := by
  induction x using List.twoStepInduction generalizing s with
  | nil => exact (Bool.and_true _).symm
  | singleton b =>
    cases b with
    | true => exact (Bool.and_true _).symm
    | false =>
      change A.batch.fromState (endOfFrame A s) [] = (A.result s && true)
      cases hs : A.result s <;> simp [endOfFrame,hs] <;> rfl
  | cons_cons b c x ih _ =>
    cases b with
    | true => exact ih (A.step s c)
    | false =>
      change A.batch.fromState (endOfFrame A s) (c::x) = (A.result s && A.batch.eval (c::x))
      cases hs : A.result s <;> simp [endOfFrame,hs,Meter.rejected]
      rfl

theorem Meter.cons (A : Meter α) (b : Bool) (x : Word) :
    A.batch.eval (b::x) = (A.eval (undelimit (b::x)) && A.batch.eval (dropDelimited (b::x))) := by
  have he := A.current A.start (b::x)
  cases b <;> exact he

theorem Meter.all (A : Meter α) (x : Word) :
    A.batch.eval x = (frames x).all A.eval := by
  suffices h : ∀ n (y : Word), y.length ≤ n → A.batch.eval y = (frames y).all A.eval from
    h _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have : y = [] := by simpa using hy
    rw [this,frames_nil]
    rfl
  | succ n ih =>
    rintro (_|⟨b,y⟩) hy
    · rw [frames_nil]; rfl
    rw [A.cons,First.frames_cons,List.all_cons,ih _ (Nat.le_of_lt_succ
      ((length_dropDelimited_lt (by simp : b::y ≠ [])).trans_le hy))]

end QGCT.Consistency.Benchmark
