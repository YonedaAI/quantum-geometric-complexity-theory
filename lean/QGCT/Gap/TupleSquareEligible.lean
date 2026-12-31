module

public import QGCT.Gap.TupleSquareBound

/-!
# An elementary criterion for two certificates per terminal

Outside the eligible helpers, every other wire takes both
opposite-value patterns against each terminal and has a
common false row with it. This excludes every such parent
in a genuinely new terminal gate. Two distinct terminal
functions cannot dominate one another.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


structure Eligible (E H : Pool n) : Prop where
  separated : Disjoint E H
  varies (x : BooleanFunction n) : x ∈ E → ∀ b, ∃ t, x t = b
  crosses (x : BooleanFunction n) : x ∈ E → ∀ y, y ∉ H → x ≠ y → ∀ b, ∃ t, x t = b ∧ y t = !b
  common (x : BooleanFunction n) : x ∈ E → ∀ y, y ∉ H → x ≠ y → ∃ t, x t = false ∧ y t = false

def meet (x y : BooleanFunction n) : BooleanFunction n := fun t => x t && y t

def join (x y : BooleanFunction n) : BooleanFunction n := fun t => x t || y t

def invert (x : BooleanFunction n) : BooleanFunction n := fun t => !(x t)

theorem meet_swap (x y : BooleanFunction n) : meet x y = meet y x :=
  funext fun _ => Bool.and_comm _ _

theorem join_swap (x y : BooleanFunction n) : join x y = join y x :=
  funext fun _ => Bool.or_comm _ _

theorem Eligible.meet_left (h : Eligible E H) (hx : meet x y ∈ E)
    (hn : meet x y ≠ x) : x ∈ H := by
  by_contra hh
  obtain ⟨t,ht,hu⟩ := h.crosses _ hx _ hh hn true
  simp [meet,hu] at ht

theorem Eligible.join_left (h : Eligible E H) (hx : join x y ∈ E)
    (hn : join x y ≠ x) : x ∈ H := by
  by_contra hh
  obtain ⟨t,ht,hu⟩ := h.crosses _ hx _ hh hn false
  simp [join,hu] at ht

theorem Eligible.inverse (h : Eligible E H) (hx : invert x ∈ E)
    (hn : invert x ≠ x) : x ∈ H := by
  by_contra hh
  obtain ⟨t,ht,hu⟩ := h.common _ hx _ hh hn
  simp [invert,hu] at ht

theorem Eligible.coincide (h : Eligible E H) (hm : meet x y ∈ E) (hj : join x y ∈ E) :
    meet x y = join x y := by
  by_contra hn
  obtain ⟨t,ht,hu⟩ := h.crosses _ hm _ (Set.disjoint_left.mp h.separated hj) hn true
  simp [meet] at ht
  simp [join,ht] at hu

def output (E : Pool n) (a : Code n) : BooleanFunction n :=
  match a with
  | (x,none) => invert x
  | (x,some y) => if x = y then invert x else if meet x y ∈ E then meet x y else join x y

theorem Eligible.hitMeet (hn : x ≠ y) (hx : meet x y ∈ E) :
    output E (x,some y) = meet x y := by simp [output,hn,hx]

theorem Eligible.hitJoin (h : Eligible E H) (hn : x ≠ y) (hx : join x y ∈ E) :
    output E (x,some y) = join x y := by
  simp only [output,ite_eq_right hn]
  split
  · exact h.coincide (by assumption) hx
  rfl

end Square

end QGCT.Gap.Tuple