module

public import QGCT.Quantum.ResidualTerminal
public import QGCT.Quantum.EscapeTruth

/-!
# Activating a monotone boundary in a residual circuit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

open QGCT.Quantum.Surplus (logic logic_force)
open QGCT.Quantum.Escape (required first both ordered)

variable {n k t K : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
  {π : BitString n → Prop} {R : Frame C A π} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical


/-- A monotone live region enclosing every reader of one input.
Its exits are gates with a distinct raw control and a parent inside.
Controls occurring twice at the boundary have no other readers. -/
structure Fence (R : Frame C A π) (i : Fin n) (P B : Finset (Fin C.size)) where
  label : Fin C.size → Fin n
  parent : Fin C.size → Fin C.size
  bit : Fin C.size → Bool
  reverse : Bool
  active : i ∈ R.active
  controls : ∀ g ∈ B, label g ∈ R.active
  raw : R.readers (.input i) ⊆ P
  not_target : ∀ {g}, g ∈ B → label g ≠ i
  mono : ∀ g ∈ P, (∃ b u v, R.Pair g b u v ∧ (g ∈ R.readers (.input i) → reverse = false)) ∨
    (reverse = true ∧ g ∈ R.live ∧ R.form g = .pass (.lit (.input i) false))
  exit : ∀ g ∈ P, R.exits g ⊆ P ∪ B
  outside : ∀ g ∈ B, g ∉ P
  inside : ∀ g ∈ B, parent g ∈ P
  pair : ∀ g ∈ B, R.Pair g (bit g) (.input (label g)) (.gate (parent g))
  limit : ∀ g ∈ B, ∀ h ∈ B, g ≠ h → label g = label h →
    ∀ r ∈ R.readers (.input (label g)), r = g ∨ r = h

namespace Fence

variable (D : R.Fence i P B)

def labels := insert i (B.image D.label)

lemma labelled (hg : g ∈ B) : D.label g ∈ D.labels :=
  mem_insert_of_mem (mem_image_of_mem _ hg)

lemma labels_sub : D.labels ⊆ R.active :=
  insert_subset D.active (image_subset_iff.mpr D.controls)

def pins := (D.labels.biUnion fun i => R.shield (.input i)) ∪
  (P.biUnion fun g => R.shield (.gate g)) ∪ (P ∪ B).biUnion R.context

lemma free : Disjoint D.pins R.active := by
  apply disjoint_left.mpr
  intro i hi h
  rcases mem_union.mp hi with e|e
  · rcases mem_union.mp e with e|e
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp e
      exact disjoint_left.mp (R.shield_free (w:=.input j)) hj h
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp e
    exact disjoint_left.mp (R.shield_free (w:=.gate g)) hg h
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp e
  exact disjoint_left.mp (R.free g) hg h

end Fence

/-- A promised exterior supports all fillings of the boundary and local pins. -/
structure Prepared (R : Frame C A π) (i : Fin n) (P B : Finset (Fin C.size))
    extends R.Fence i P B where
  base : BitString n
  valid : ∀ x, Varies x base (toFence.labels ∪ toFence.pins) → π x

namespace Prepared

variable (D : R.Prepared i P B)

def ready (x : BitString n) : BitString n :=
  fun i => if i ∈ D.pins then R.z i else if i ∈ D.labels then x i else D.base i

lemma vary (x : BitString n) : Varies (D.ready x) D.base (D.labels ∪ D.pins) := by
  intro i hi
  obtain ⟨h,h'⟩ := notMem_union.mp hi
  simp [ready,h,h']

lemma promised (x : BitString n) : π (D.ready x) := D.valid _ (D.vary x)

lemma value (x : BitString n) (hi : j ∈ D.labels) : D.ready x j = x j :=
  (ite_eq_right (fun h => disjoint_left.mp D.free h (D.labels_sub hi))).trans (ite_eq_left hi)

lemma fixed (x : BitString n) : Fixed (D.ready x) R.z D.pins :=
  fun _ h => ite_eq_left h

lemma same (x y : BitString n) (h : x j = y j) : D.ready x j = D.ready y j :=
  if_congr Iff.rfl rfl (if_congr Iff.rfl h rfl)

def gate (g : Fin C.size) (x : BitString n) :=
  if g ∈ R.live then sig C g (D.ready x) else false

lemma live (hg : g ∈ R.live) (x : BitString n) :
    D.gate g x = sig C g (D.ready x) := ite_eq_left hg

include D in
lemma core (hg : g ∈ P) : g ∈ R.live := by
  rcases D.mono _ hg with ⟨_,_,_,he,_⟩|e
  · exact R.binary_subset he.binary
  exact e.2.1

lemma negate (hg : g ∈ P) (he : R.form g = .pass (.lit (.input i) false))
    (x : BitString n) : D.gate g x = !x i := by
  have hl := D.core hg
  rw [D.live hl,sig,← R.explain _ hl _ (D.promised x) (fun _ hr =>
    D.fixed x _ (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_union_left _ hg,hr⟩))),he]
  exact congrArg Bool.not (D.value x (j:=i) (mem_insert_self _ _))

lemma explain (hg : g ∈ P ∪ B) (x : BitString n) (b : Bool) (p w : Wire n C.size)
    (hp : R.Pair g b p w) :
    D.gate g x = logic b (traceAt C (D.ready x) p) (traceAt C (D.ready x) w) := by
  have hl := R.binary_subset hp.binary
  rw [D.live hl,sig,(R.explain _ hl _ (D.promised x) (fun _ hr =>
    D.fixed x _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hg,hr⟩)))).symm]
  rcases hp with h|h
  · rw [h,merge_eval];rfl
  rw [h,merge_eval,merge_comm];rfl

def inbound (g : Fin C.size) (x : BitString n) := D.gate (D.parent g) x

lemma eval (hg : g ∈ B) (x : BitString n) :
    D.gate g x = logic (D.bit g) (x (D.label g)) (D.inbound g x) := by
  rw [D.explain (mem_union_right _ hg) x _ _ _ (D.pair _ hg),inbound,
    D.live (D.core (D.inside _ hg))]
  change logic (D.bit g) (D.ready x (D.label g)) _ = _
  rw [D.value _ (D.labelled hg)]

lemma preserve (hg : g ∈ B) (_hi : x i = y i)
    (hs : ∀ r, r < g → D.gate r x = D.gate r y) :
    D.inbound g x = D.inbound g y :=
  hs _ (exit_lt (D.pair _ hg).right)

end Prepared

end Frame
end QGCT.Quantum.Residual
