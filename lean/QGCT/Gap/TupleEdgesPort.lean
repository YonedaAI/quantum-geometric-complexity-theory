module

public import QGCT.Gap.TupleEdges

/-!
# Each group has a unique active endpoint and two visible coordinates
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


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


def group (P : Scheme g G) (w : BitString g) (b : Bool) : Fin G :=
  if b then (P w).val.2 else (P w).val.1

theorem ordered (P : Scheme g G) (w : BitString g) :
    group P w false < group P w true := (P w).property

theorem identify (P : Scheme g G) (w : BitString g) : Function.Injective (group P w) := by
  have hh := (ordered P w).ne
  intro b c he
  cases b <;> cases c <;> first | rfl | exact (hh he).elim | exact (hh he.symm).elim

theorem same {x y : BitString g}
    (hh : ∀ b, ∃ a, group P x b = group P y a) : x = y := by
  obtain ⟨a,ha⟩ := hh false
  obtain ⟨b,hb⟩ := hh true
  have ho := ordered P x
  rw [ha,hb] at ho
  have hl := ordered P y
  cases a <;> cases b
  · exact (lt_irrefl _ ho).elim
  · exact P.injective (Subtype.ext (Prod.ext ha hb))
  · exact (hl.not_gt ho).elim
  exact (lt_irrefl _ ho).elim

def hasGroup (P : Scheme g G) (d : ℕ) (b : Bool) (i : Fin G) :
    BooleanFunction (arity g d) :=
  fun x => decide (group P (tag x) b = i)

def digit (g : ℕ) (b c : Bool) (w : BitString d) : BooleanFunction (arity g d) :=
  fun x => decide (part x b c = w)

def axis (P : Scheme g G) (i : Fin G) (c : Bool) (w : BitString d) :
    BooleanFunction (arity g d) :=
  fun x => (hasGroup P d false i x && digit g false c w x) ||
    (hasGroup P d true i x && digit g true c w x)

theorem axis_true {w : BitString d} {c : Bool} :
    axis P i c w u = true ↔ ∃ b, group P (tag u) b = i ∧ part u b c = w := by
  simp [axis,hasGroup,digit,Bool.exists_bool]

def vertex (P : Scheme g G) (i : Fin G) (a z : BitString d) : BooleanFunction (arity g d) :=
  fun x => axis P i false a x && axis P i true z x

theorem vertex_true {a z : BitString d} :
    vertex P i a z u = true ↔
      ∃ b, group P (tag u) b = i ∧ part u b false = a ∧ part u b true = z := by
  rw [vertex,Bool.and_eq_true,axis_true,axis_true]
  constructor
  · rintro ⟨⟨b,hb,ha⟩,⟨c,hc,hz⟩⟩
    obtain rfl := identify P _ (hb.trans hc.symm)
    exact ⟨b,hb,ha,hz⟩
  rintro ⟨b,hb,ha,hz⟩
  exact ⟨⟨_,hb,ha⟩,⟨_,hb,hz⟩⟩

end Edges

end Cells

end QGCT.Gap.Tuple