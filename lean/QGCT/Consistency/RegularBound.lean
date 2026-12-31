module

public import QGCT.Consistency.FrameAutomata

/-!
# A fixed 26-state language already has the same gate lower bound

The language is the success predicate of the all-false assignment
under the actual binary formula decoder, including malformed words.
The automaton tracks a literal's sign, then takes a negated universal
test within clauses and a universal test across clauses.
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


abbrev Sign := Option (Option (Option Bool))

def signStep : Sign → Bool → Sign
  | none,false => some (some none)
  | none,true => some none
  | some none,_ => none
  | some (some none),b => some (some (some b))
  | some (some (some b)),_ => some (some (some b))

def sign : Meter Sign :=
  ⟨none,signStep,fun s => match s with
    | some (some (some b)) => b
    | _ => false⟩

theorem sign_done (x : Word) (b : Bool) : sign.fromState (some (some (some b))) x = b := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem sign_read (x : Word) : sign.eval x = (lit x).2 := by
  change sign.eval x = (dropDelimited x).headD false
  induction x using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c x ih _ =>
    cases b with
    | true => exact ih
    | false => exact sign_done x c

abbrev States := Batch (Batch Sign)

def reader : Meter States := sign.batch.flip.batch

theorem reader_clause (x : Word) :
    sign.batch.flip.eval x = Clause.eval dark (clause x) := by
  rw [Meter.flip_eval,Meter.all,Clause.eval,clause,List.any_map,List.any_eq_not_all_not]
  congr 2
  funext i
  rw [Function.comp_apply,Literal.eval,dark,sign_read]
  cases (lit i).2 <;> rfl

theorem reader_eval (x : Word) : reader.eval x = zero x := by
  rw [reader,Meter.all,zero,CNF.eval,parse,List.all_map]
  exact congrArg (List.all (frames x)) (funext reader_clause)

def dfa : DFA Bool States := reader.dfa

theorem states : Fintype.card States = 26 := by simp [States,Sign,Batch]

theorem recognized : dfa.accepts = Master.language zero := by
  ext x
  change reader.eval x = true ↔ zero x = true
  rw [reader_eval]

theorem regular : (Master.language zero).IsRegular :=
  ⟨States,inferInstance,dfa,recognized⟩

theorem regular_gates (n : ℕ) :
    2*n+n/37-72 ≤ complexity interpretation (Circuits.single (dfa.accepts.slice n)) := by
  rw [recognized]
  exact zero_sound.gates n

end QGCT.Consistency.Benchmark
