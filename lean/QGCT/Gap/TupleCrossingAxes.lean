module

public import QGCT.Gap.TupleCrossingTags

/-!
# A vertex lies at the intersection of a row and a column in its group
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

variable {P : Plan g G}


def basis (P : Plan g G) (s b : Bool) (i : Fin G) (x : BitString (arity g d)) :=
  active (mode P x) s b ∧ group P x b = i

def band (P : Plan g G) (s : Bool) (i : Fin G) (w : BitString d) :
    BooleanFunction (arity g d) :=
  fun x => decide (∃ b, basis P s b i x ∧ row x b = w)

def strip (P : Plan g G) (s : Bool) (i : Fin G) (u : Option (BitString d)) :
    BooleanFunction (arity g d) :=
  fun x => decide (∃ b, basis P s b i x ∧ paint P s x b = u)

def vertex (P : Plan g G) (s : Bool) (i : Fin G) (w : BitString d)
    (a : Option (BitString d)) : BooleanFunction (arity g d) :=
  fun x => band P s i w x && strip P s i a x

theorem vertex_true {w : BitString d} {a : Option (BitString d)} :
    vertex P s i w a u = true ↔
      ∃ b, basis P s b i u ∧ row u b = w ∧ paint P s u b = a := by
  rw [vertex,Bool.and_eq_true,band,strip,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b,hb,ha⟩,⟨c,hc,hz⟩⟩
    obtain rfl := unique P u (hb.2.trans hc.2.symm)
    exact ⟨b,hb,ha,hz⟩
  rintro ⟨b,hb,ha,hz⟩
  exact ⟨⟨_,hb,ha⟩,⟨_,hb,hz⟩⟩

def endpoint (P : Plan g G) (s : Bool) (v : BitString (arity g d)) (b : Bool) :=
  vertex P s (group P v b) (row v b) (paint P s v b)

theorem accepts (ha : active (mode P v) s b) : endpoint P s v b v = true :=
  vertex_true.mpr ⟨b,⟨ha,rfl⟩,rfl,rfl⟩

theorem compare {σ : Bool → Bool} (h : ∀ b, endpoint P (σ b) v b u = true) :
    pair P u = pair P v ∧ row u = row v ∧
      ∀ b, active (mode P u) (σ b) b ∧ paint P (σ b) u b = paint P (σ b) v b := by
  have hm (b) := vertex_true.mp (h b)
  have hp : pair P u = pair P v := same (P:=P) (fun b => by
    obtain ⟨a,ha,_⟩ := hm b
    exact ⟨a,ha.2.symm⟩) |>.symm
  refine ⟨hp,?_,?_⟩
  · funext b
    obtain ⟨a,ha,hr,_⟩ := hm b
    obtain rfl := endpoint_eq hp ha.2
    exact hr
  intro b
  obtain ⟨a,ha,_,hc⟩ := hm b
  obtain rfl := endpoint_eq hp ha.2
  exact ⟨ha.1,hc⟩

end Crossing

end Cells

end QGCT.Gap.Tuple