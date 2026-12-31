module

public import QGCT.Cycles.SatSupport

/-!
# A five-state support bound for the actual SAT input language

Read a candidate suffix from right to left. A parser arriving from the
left can be starting a frame, expecting a payload bit, or inside a frame
with a payload bit already read. Keep the set of permitted arrival states.
The empty suffix permits all arrivals, relaxing the last incomplete frame.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Frame

inductive Context where
  | dead
  | payload
  | eitherBoundary
  | continuing
  | any
  deriving DecidableEq, Fintype

open Context

def start : Context → Bool
  | eitherBoundary | any => true
  | _ => false

def waiting : Context → Bool
  | payload | continuing | any => true
  | _ => false

def ready : Context → Bool
  | continuing | eitherBoundary | any => true
  | _ => false

def add (b : Bool) : Context → Context
  | dead => dead
  | payload => if b then eitherBoundary else dead
  | eitherBoundary => if b then payload else continuing
  | continuing => if b then any else payload
  | any => if b then any else continuing

theorem transitions : ∀ b c,
    start (add b c) = (b && waiting c) ∧ waiting (add b c) = ready c ∧
    ready (add b c) = if b then waiting c else start c := by decide

def parse : List Bool → Context
  | [] => any
  | b :: w => add b (parse w)

theorem following (x : List Bool) (h : start (parse (dropDelimited x)) = true) :
    ready (parse x) = true := by
  match x with
  | [] => rfl
  | [true] => rfl
  | false :: w =>
    rw [parse, (transitions _ _).2.2]
    exact h
  | true :: b :: w =>
    rw [parse, (transitions _ _).2.2,ite_eq_left rfl,parse,(transitions _ _).2.1]
    exact following w h

theorem support (x : List Bool) (h : [] ∉ frames x) : start (parse x) = true := by
  fun_induction frames x with
  | case1 => rfl
  | case2 x hx ih =>
    have ht := following x (ih (fun he => h (List.mem_cons_of_mem _ he)))
    cases x with
    | nil => rfl
    | cons b l =>
      cases b with
      | false => exact (h (List.mem_cons_self ..)).elim
      | true =>
        rw [parse,(transitions _ _).2.2] at ht
        rw [parse,(transitions _ _).1,Bool.true_and]
        exact ht

theorem supports_sat (x w : BitString n) (h : rows sat n x w = true) :
    start (parse (List.ofFn x)) = true := by
  apply support
  intro he
  exact Bool.false_ne_true ((rejected he _).symm.trans h)

def sub (c d : Context) : Bool :=
  (!start c || start d) && (!waiting c || waiting d) && (!ready c || ready d)

def pinBit (b : Bool) (c : Context) : Bool := !sub (add (!b) c) (add b c)

def debt : Context → ℕ
  | dead => 3
  | payload => 2
  | eitherBoundary | continuing => 1
  | any => 0

theorem debt_step : ∀ b c, 2 * (pinBit b c).toNat + debt c ≤ 1 + debt (add b c) := by
  decide

theorem force_step : ∀ b c t d, sub d c = true → (pinBit b c = true → t = b) →
    sub (add t d) (add b c) = true := by
  decide

theorem sub_start : ∀ c d, sub c d = true → start c = true → start d = true := by decide

theorem sub_ready : ∀ c d, sub c d = true → ready c = true → ready d = true := by decide

end Frame

end PrefixGeometry

end QGCT.Cycles
