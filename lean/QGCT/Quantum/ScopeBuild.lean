module

public import QGCT.Quantum.ScopeOwner
public import QGCT.Quantum.LocalEstimate

/-!
# Unfolding retained trees into normalized De Morgan terms

A mask is a formal variable labelled by its unique raw input.
An earlier root is a boundary leaf. Every other gate in the tree
is expanded with immediate constant propagation.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

def build {α : Type*} (op : Op) (v : Fin (signature.Arity op) → Term α) : Term α :=
  match op with
  | .const b => .const b
  | .not => (v 0).flip
  | .and => .join false (v 0) (v 1)
  | .or => .join true (v 0) (v 1)

lemma run_build {α : Type*} (op : Op) (v : Fin (signature.Arity op) → Term α)
    (f : α → Bool) :
    (build op v).run f = interpretation op (fun j => (v j).run f) := by
  cases op with
  | const => rfl
  | _ => simp [build,interpretation,chooseBit]

lemma tally_build {α : Type*} (op : Op) (v : Fin (signature.Arity op) → Term α)
    (w : α → ℕ) : (build op v).tally w ≤ ∑ a, (v a).tally w := by
  cases op with
  | const b => exact Nat.zero_le _
  | not => simp [build]
  | and =>
    change (Term.join false (v 0) (v 1)).tally w ≤ ∑ a : Fin 2, (v a).tally w
    rw [Fin.sum_univ_two]
    exact Term.tally_join _ _ _ _
  | or =>
    change (Term.join true (v 0) (v 1)).tally w ≤ ∑ a : Fin 2, (v a).tally w
    rw [Fin.sum_univ_two]
    exact Term.tally_join _ _ _ _

def tag (M : Masking C A) (g : Fin C.size) : Piece n C.size :=
  if h : g ∈ M.read.marked then .atom (.input (mem_image.mp h).choose.val)
  else .const false

lemma tag_marker (i : ↥M.S) : tag M (M.read.marker i) = .atom (.input i.val) := by
  rw [tag,dite_eq_left (M.read.marker_mem i)]
  rw [M.unique (mem_image.mp (M.read.marker_mem i)).choose_spec.2]

def below : Wire n C.size → Piece n C.size
  | .input i => .atom (.input i)
  | .gate g =>
    if g ∈ Z.roots then .atom (.gate g) else
    if g ∈ M.read.marked then tag M g else
      build (C.program.lines g).op fun a => below ((C.program.lines g).wires a)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

def tree (g : Fin C.size) :=
  if g ∈ M.read.marked then tag M g else
    build (C.program.lines g).op fun a => Z.below ((C.program.lines g).wires a)

lemma below_root {g : Fin C.size} (h : g ∈ Z.roots) : Z.below (.gate g) = .atom (.gate g) := by
  rw [below,ite_eq_left h]

lemma below_inside {g : Fin C.size} (h : g ∉ Z.roots) : Z.below (.gate g) = Z.tree g := by
  rw [below,ite_eq_right h]; rfl

lemma tree_marker (i : ↥M.S) : Z.tree (M.read.marker i) = .atom (.input i.val) := by
  rw [tree,ite_eq_left (M.read.marker_mem i),tag_marker]

lemma tree_tally {g : Fin C.size} (hg : g ∉ M.read.marked) (w : Wire n C.size → ℕ) :
    (Z.tree g).tally w ≤ ∑ a, (Z.below ((C.program.lines g).wires a)).tally w := by
  rw [tree,ite_eq_right hg]
  exact tally_build _ _ _

end QGCT.Quantum.Scope.Masking.Anchors
