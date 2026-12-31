module

public import QGCT.Quantum.ContourSimple
public import QGCT.Quantum.TideLift

/-!
# A positive interior with one paired exit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


/-- All exits from a monotone region except the outer reader of one
coordinate meet two readers of a control with the same predecessor.
The control may move to preserve both outputs. Neither the outer
reader nor its other operand is required to come first. -/
structure PairedCut (D : Frame C A π) (k e : ℕ) where
  pivot : Fin n
  mate : Fin n
  inside : Finset (Fin C.size)
  outer : Fin C.size
  first : Fin C.size
  second : Fin C.size
  source : Fin C.size
  bit : Bool
  side : Wire n C.size
  different : pivot ≠ mate
  active : ({pivot,mate} : Finset _) ⊆ D.active
  cheap : ∀ j ∈ ({pivot,mate} : Finset _), D.expense (.input j) ≤ k
  cost : ∀ g ∈ inside, D.expense (.gate g) ≤ k
  size : inside.card ≤ e
  raw : D.readers (.input pivot) ⊆ insert outer inside
  paired : D.readers (.input mate) = {first,second}
  main : D.Pair outer bit (.input pivot) side
  left : D.Pair first bit (.input mate) (.gate source)
  right : D.Pair second (!bit) (.input mate) (.gate source)
  within : source ∈ inside
  off : Disjoint inside {outer,first,second}
  mono : ∀ g ∈ inside, ∃ b p w, D.Pair g b p w
  closed : ∀ g ∈ inside, D.exits g ⊆ inside ∪ {first,second}
  out : D.out ∉ inside
  tail : Fin C.size
  bind : ∃ b w, D.Pair tail b (.gate first) w
  paid : ({outer,first,second,tail} : Finset _) ⊆ D.mass
  four : ({outer,first,second,tail} : Finset _).card = 4

namespace PairedCut

variable (a : D.PairedCut k e)

def labels := ({a.pivot,a.mate} : Finset _)
def ends := ({a.outer,a.first,a.second} : Finset _)
def region := a.inside ∪ a.ends
def gains := ({a.outer,a.first,a.second,a.tail} : Finset _)
def cover := insert a.tail a.region
def pins := D.screenPins a.labels a.inside a.region

lemma subcover : a.region ⊆ a.cover := subset_insert _ _

lemma area : a.region.card ≤ e+3 :=
  (card_union_le _ _).trans (Nat.add_le_add a.size ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _)))

lemma fee (hb : D.Bound K) : a.pins.card ≤ (e+2)*(k*K)+(e+3)*K :=
  (screenPins_card hb a.cheap a.cost).trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (by have ht : (insert a.pivot {a.mate} : Finset _).card ≤ 2 := card_le_two
                                have := a.size
                                omega))
    (Nat.mul_le_mul_right _ a.area))

lemma free : Disjoint a.pins D.active := D.screenPins_free _ _ _

lemma inputs (hj : j ∈ a.labels) : D.readers (.input j) ⊆ a.region := by
  rcases mem_insert.mp hj with rfl|he
  · exact a.raw.trans (insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left)
  rw [mem_singleton.mp he,a.paired]
  exact (subset_insert _ _).trans subset_union_right

lemma enters (hg : g ∈ a.inside) (hq : g ∈ D.readers (.input j))
    (hj : j ∈ a.labels) : j = a.pivot := by
  refine (mem_insert.mp hj).resolve_right ?_
  intro he
  rw [mem_singleton.mp he,a.paired] at hq
  exact disjoint_left.mp a.off hg (mem_insert_of_mem hq)

lemma early (hg : g ∈ D.readers (.input a.mate)) : a.source < g := by
  rw [a.paired] at hg
  rcases mem_insert.mp hg with rfl|h
  · exact exit_lt a.left.right
  rw [mem_singleton.mp h]
  exact exit_lt a.right.right

end PairedCut

end QGCT.Quantum.Residual.Frame
