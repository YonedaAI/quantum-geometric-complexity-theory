module

public import QGCT.Refinement.Rows

/-!
# A rotation-invariant order detects a quarter of the new disagreements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

variable [DecidableEq J] [DecidableEq B] {π : J → B} {w : J → ℤ} {F G : I → J}

def rises (T : Type*) [Fintype T] [DecidableEq T] (π : J → B) (w : J → ℤ) (F G : I → J) :=
  ascend (liftLabels T π) (total T w) (liftLabels T F) (liftLabels T G)

variable (T : Type*) [Fintype T] [DecidableEq T]

omit [DecidableEq J] in
theorem rises_card (π : J → B) (w : J → ℤ) (F G : I → J) :
    #{x : T → {i // π (F i) = π (G i)} | ∑ i, delta π w F G (x i) ≠ 0} ≤
    #(rises T π w F G) + #(rises T π w G F) := by
  let e := (loopEquiv T (π ∘ F) (π ∘ G)).symm
  apply le_trans _ (card_union_le (rises T π w F G) (rises T π w G F))
  apply card_le_card_of_injOn (fun x => (e x).val)
  · intro x hx
    have he : total T w (F ∘ (e x).val) ≠ total T w (G ∘ (e x).val) := by
      apply sub_ne_zero.mp
      rw [total,total,← Finset.sum_sub_distrib]
      exact (mem_filter.mp hx).2
    rcases he.lt_or_gt with hu|hd
    · exact mem_union_left _ (mem_filter.mpr ⟨(in_loops ..).mpr (e x).property,hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(in_loops ..).mpr (e x).property.symm,hd⟩)
  · intro x _ y _ he
    exact e.injective (Subtype.ext he)

theorem BitSplit.count (h : BitSplit π w F G) :
    #(loops (π ∘ F) (π ∘ G)) ^ Fintype.card T ≤
    #(loops F G) ^ Fintype.card T + 2*(#(rises T π w F G) + #(rises T π w G F)) := by
  rename_i instT
  have ht : instT = Classical.typeDecidableEq T := Subsingleton.elim _ _
  subst instT
  have hs : Three (delta π w F G) := fun i => h.signs i.val
  have hh := visible _ hs T
  rw [h.delta_zero, Fintype.card_subtype] at hh
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (rises_card T π w F G)) _)

omit [DecidableEq J] in
theorem rises_subset (π : J → B) (w : J → ℤ) (F G : I → J) :
    rises T π w F G ⊆ loops (liftLabels T (π ∘ F)) (liftLabels T (π ∘ G)) :=
  filter_subset _ _
end QGCT.Refinement
