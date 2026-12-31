module

public import QGCT.Gap.TupleCrossing

/-!
# The ordered endpoint groups are recoverable in any bank
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}


abbrev Plan (g G : ℕ) := BitString g ↪ Mode × Pair G

variable {P : Plan g G}

def mode (P : Plan g G) (u : BitString (arity g d)) := (P (tag u)).1

def pair (P : Plan g G) (u : BitString (arity g d)) := (P (tag u)).2

def group (P : Plan g G) (u : BitString (arity g d)) (b : Bool) : Fin G :=
  if b then (pair P u).val.2 else (pair P u).val.1

def col (x : BitString (arity g d)) (b : Bool) := part x b true

def row (x : BitString (arity g d)) (b : Bool) := part x b false

def paint (P : Plan g G) (s : Bool) (x : BitString (arity g d)) (b : Bool) :=
  color (mode P x) (col x) s b

theorem ordered (P : Plan g G) (u : BitString (arity g d)) :
    group P u false < group P u true := (pair P u).property

theorem unique (P : Plan g G) (u : BitString (arity g d)) :
    Function.Injective (group P u) := by
  have hh := (ordered P u).ne
  intro b c he
  cases b <;> cases c <;> first | rfl | exact (hh he).elim | exact (hh he.symm).elim

theorem same (hh : ∀ b, ∃ a, group P u b = group P v a) : pair P u = pair P v := by
  obtain ⟨a,ha⟩ := hh false
  obtain ⟨b,hb⟩ := hh true
  have ho := ordered P u
  rw [ha,hb] at ho
  have hl := ordered P v
  cases a <;> cases b
  · exact (lt_irrefl _ ho).elim
  · exact Subtype.ext (Prod.ext ha hb)
  · exact (hl.not_gt ho).elim
  exact (lt_irrefl _ ho).elim

theorem endpoint_eq (hh : pair P u = pair P v) (hg : group P u b = group P v c) : b = c := by
  apply unique P v
  simpa only [group,hh] using hg

theorem identify (hp : pair P u = pair P v) (hm : mode P u = mode P v)
    (hr : row u = row v) (hc : col u = col v) : u = v := by
  apply Edges.join (P.injective (Prod.ext hm hp))
  intro b c
  cases c
  · exact congrFun hr b
  exact congrFun hc b

end Crossing

end Cells

end QGCT.Gap.Tuple