module

public import QGCT.Gap.CutBlock
public import QGCT.BooleanSemantics.CycleCounts
public import QGCT.BooleanSemantics.Hamiltonian

/-!
# Hamiltonian existence on an active vertex set

The ambient graph always has m² entries. An exposed row replaces
selected outgoing arc variables by assigned values. No other
variable is altered.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

abbrev arc (i j : Fin m) := finProdFinEquiv (i,j)

theorem arc_eq : arc i j = arc u v ↔ i = u ∧ j = v := by
  simp [arc]

theorem arc_inj (i : Fin m) : Function.Injective (arc i) :=
  fun _ _ h => (arc_eq.mp h).2

def graph (U : Finset (Fin m)) : BooleanFunction (m*m) := fun x =>
  decide (∃ σ ∈ cyclesOn U, ∀ i ∈ U, x (arc i (σ i)) = true)

theorem graph_iff : graph U x = true ↔ ∃ σ ∈ cyclesOn U, ∀ i ∈ U, x (arc i (σ i)) = true :=
  decide_eq_true_iff

@[simp] theorem graph_univ (m : ℕ) : graph (univ : Finset (Fin m)) = directedHamiltonian m := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [graph_iff,directedHamiltonian_iff,arc]

def indexed (F : Fin m → Fin m → Bool) : BitString (m*m) :=
  fun e => Function.uncurry F (finProdFinEquiv.symm e)

@[simp] theorem indexed_arc (F : Fin m → Fin m → Bool) (i j : Fin m) :
    indexed F (arc i j) = F i j := by simp [indexed,arc]

def assign (u : Fin m) (A : Finset (Fin m)) (z : BitString m) (x : BitString (m*m)) :=
  indexed fun i j => if i = u ∧ j ∈ A then z j else x (arc i j)

def row (U : Finset (Fin m)) (u : Fin m) (A : Finset (Fin m)) (z : BitString m) :=
  graph U ∘ assign u A z

@[simp] theorem assign_arc :
    assign u A z x (arc i j) = if i = u ∧ j ∈ A then z j else x (arc i j) :=
  indexed_arc _ _ _

@[simp] theorem row_empty (U : Finset (Fin m)) (u : Fin m) (z : BitString m) :
    row U u ∅ z = graph U := by
  have he : assign u ∅ z = id := by
    funext x e
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
    change assign u ∅ z x (arc i j) = x (arc i j)
    simp
  rw [row,he,Function.comp_id]

theorem row_next (U : Finset (Fin m)) (u : Fin m) (z : BitString m) (hi : i ∉ A) (b : Bool) :
    row U u A z ∘ pin (arc u i) b = row U u (insert i A) (Function.update z i b) := by
  funext x
  apply congrArg (graph U)
  funext e
  obtain ⟨⟨r,s⟩,rfl⟩ := finProdFinEquiv.surjective e
  change assign u A z (pin (arc u i) b x) (arc r s) =
    assign u (insert i A) (Function.update z i b) x (arc r s)
  by_cases hr : r = u
  · subst r
    by_cases hs : s = i
    · subst s
      simp [hi,pin]
    simp [hs,pin]
  simp [hr,pin]

theorem arc_exists (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    ∃ σ ∈ cyclesOn U, σ u = v := by
  have he := card_cyclesOn_arc (mem_erase.mpr ⟨hne,hu⟩) hv
  rw [card_cyclesOn] at he
  obtain ⟨σ,hσ⟩ := card_pos.mp (he.symm ▸ Nat.factorial_pos _ : 0 < _)
  exact ⟨σ,mem_filter.mp hσ⟩

def witness (σ : Equiv.Perm (Fin m)) := indexed fun i j => decide (σ i = j)

@[simp] theorem witness_arc : witness σ (arc i j) = decide (σ i = j) :=
  indexed_arc _ _ _

theorem witness_yes (hσ : σ ∈ cyclesOn U) (hw : σ u ∉ A) :
    row U u A z (witness σ) = true := by
  refine graph_iff.mpr ⟨σ,hσ,fun i _ => ?_⟩
  by_cases hi : i = u
  · subst i; simp [hw]
  simp [hi]

end QGCT.Gap.Slices.Cut.Hamilton
