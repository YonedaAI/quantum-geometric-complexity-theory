module

public import QGCT.Cycles.Pivotal
public import Mathlib.Order.Preorder.Finite

/-!
# Maximal rejecting inputs and the visible partition

Any maximal rejecting set is determined by one partition of the rows.
The partition is recorded by a choice of representative for each row.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Marking

variable {I J L K : Type*}

abbrev Losses (M : Set α → Prop) := {S : Set α // Maximal (fun T => ¬M T) S}

variable {M : Set α → Prop} {T : Set α}

theorem exists_loss [Finite α] (h : ¬ M S) : ∃ T : Losses M, S ⊆ T.val := by
  let U : Set (Set α) := {T | S ⊆ T ∧ ¬M T}
  obtain ⟨T,⟨hs,ht⟩,hu⟩ := (Set.toFinite U).exists_maximal ⟨S,Set.Subset.rfl,h⟩
  exact ⟨⟨T,ht,fun V hv htv => hu ⟨hs.trans htv,hv⟩ htv⟩,hs⟩

theorem losses_iff [Finite α] (hm : Monotone M) (S : Set α) :
    M S ↔ ∀ T : Losses M, ¬ S ⊆ T.val := by
  constructor
  · exact fun h T hs => T.property.1 (hm hs h)
  intro h
  by_contra hn
  obtain ⟨T,ht⟩ := exists_loss hn
  exact h T ht

variable {P : BinaryPool α I J} {b : ℕ}
variable [Fintype I] [DecidableEq I] [Field K]

theorem Realizes.monotone (h : Realizes K P b M) : Monotone M := by
  intro S T hst hs
  by_contra ht
  obtain ⟨A,ha,he⟩ := (h.reject ht).1
  apply Nat.not_succ_le_self b
  exact (h.accept hs).2 ⟨A,fun y x hn => target_mono hst (ha y x hn),he⟩

variable {E : Form α I}

def classesOf (E : Form α I) (S : Set α) := chooseRow (E.pool.source S)

omit [Fintype I] [DecidableEq I] in
theorem join_classes (he : classesOf E S=classesOf E T) {x y : I}
    (hs : E.pool.source S x=E.pool.target S y) :
    E.pool.source (S∪T) x=E.pool.target (S∪T) y := by
  rw [Form.target] at hs ⊢
  have hh : classesOf E S x=classesOf E S (E.move y) := choose_eq.mpr hs
  rw [he] at hh
  have ht := source_iff.mp (choose_eq.mp hh)
  have h := source_iff.mp hs
  exact source_iff.mpr ⟨h.1,fun a ha => ha.elim (h.2 a) (ht.2 a)⟩

theorem Realizes.loss_le (h : Realizes K E.pool b M) (s t : Losses M)
    (he : classesOf E s.val=classesOf E t.val) : t.val ⊆ s.val := by
  obtain ⟨A,ha,hr⟩ := (h.reject s.property.1).1
  have hj : ¬ M (s.val ∪ t.val) := by
    intro hm
    exact Nat.not_succ_le_self b ((h.accept hm).2
      ⟨A,fun y x hn => join_classes he (ha y x hn),hr⟩)
  exact Set.Subset.trans Set.subset_union_right (s.property.2 hj Set.subset_union_left)

theorem Realizes.loss_injective (h : Realizes K E.pool b M) :
    Function.Injective (fun T : Losses M => classesOf E T.val) :=
  fun s t he => Subtype.ext (Set.Subset.antisymm (h.loss_le t s he.symm) (h.loss_le s t he))

theorem Realizes.loss_card [Fintype α] (h : Realizes K E.pool b M) :
    Fintype.card (Losses M) ≤ Fintype.card I ^ Fintype.card I := by
  simpa only [Fintype.card_fun] using Fintype.card_le_of_injective _ h.loss_injective

theorem Realizes.loss_rows [Fintype α] (h : Realizes K P b M) :
    Fintype.card (Losses M) ≤ Fintype.card I ^ Fintype.card I := by
  obtain ⟨E,he⟩ := normalized (h Set.univ).1
  have hh : Realizes K E.pool b M := by
    intro S
    rw [same_ranks (he S)]
    exact h S
  exact hh.loss_card

theorem Realizes.loss_base [Fintype α] (h : Realizes K P b M) :
    Fintype.card (Losses M) ≤ (2*(b+1))^(2*(b+1)) := by
  obtain ⟨r,hr,E,he⟩ := h.compress
  have hc := he.loss_card
  rw [Fintype.card_fin] at hc
  exact hc.trans ((Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right (by omega) hr))

end Marking

end Switching

end QGCT.Cycles
