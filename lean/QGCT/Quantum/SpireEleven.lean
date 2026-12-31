module

public import QGCT.Quantum.SpireUpper

/-!
# The missing fourth payment has a protected raw input
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {r s t l : Fin C.size} {α β γ : Fin n}
    {a₁ a₂ : Fin C.size}

open scoped Classical

/-- A forced direct user v of the second merge. Its companion w
will either survive unchanged or become a positive relay. -/
structure Opportunity (D : Frame C A π) (k P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size))
    (i j α β : Fin n) (g r h s t l q u v a₁ a₂ : Fin C.size) (b : Bool) : Prop
    extends D.Fork k P X Y i j α g r h s t l q u b b where
  fresh : Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α))
  capacity : D.exhausted P X Y
  label : β ∈ D.selected k X Y
  twins : D.Twins β v a₁
  user : D.Pair v b (.input β) (.gate u)
  endgate : a₂ ∈ D.exits v

lemma Fork.opportunity (a : D.Fork k P X Y i j α g r h s t l q u b b)
    (ha : D.exhausted P X Y)
    (he : Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α))) :
    ∃ β v a₁ a₂, D.Opportunity k P X Y i j α β g r h s t l q u v a₁ a₂ b := by
  have hn : l ∉ D.exits u := fun h => disjoint_right.mp he
    (by rw [a.leaves];simp : l ∈ D.marks (triad i j α)) (mem_union_right _ h)
  obtain ⟨hc,hq⟩ := a.core_clear he ha
  obtain ⟨v,hv,β,hb⟩ := a.trigger ha hn hc hq
  obtain ⟨γ,hγ,w,hw⟩ := front (a.last hv)
  have h := (mem_filter.mp hw.first).2
  rw [hb.deps] at h
  have eq : γ = β := by simpa using h
  subst γ
  obtain ⟨e,he'⟩ := a.exit (a.safe.step hv).clear
  exact ⟨β,v,w,e,a,he,ha,hγ,hw,hb,he'⟩

def eleven (D : Frame C A π) (i j α : Fin n) (q u a₂ : Fin C.size) :=
  insert a₂ (D.core i j α q u)

namespace Opportunity

variable (a : D.Opportunity k P X Y i j α β g r h s t l q u v a₁ a₂ b)

include a

lemma first : v ∈ D.exits u := a.user.right

lemma away : β ∉ triad i j α := fun h =>
  disjoint_left.mp a.fresh (mem_union_right _ a.first)
    (mem_biUnion.mpr ⟨β,h,a.twins.first⟩)

lemma beyond : a₂ ∈ D.rest k X Y :=
  a.external (a.last a.first) a.endgate

lemma clear_gate : a₂ ∉ D.core i j α q u := by
  have hlt := (exit_lt a.first).trans (exit_lt a.endgate)
  intro h
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp a.beyond).2 (marked_front a.targets h)
  rcases mem_insert.mp h with h|h
  · exact ((exit_lt a.apex.right).trans hlt).ne' h
  rcases mem_union.mp h with h|h
  · exact hlt.not_ge (a.private_rest _ h a.beyond)
  exact (mem_sdiff.mp a.beyond).2 (a.last h)

lemma fixed_user : D.FixedAt P (triad i j α) b 6 (.gate v) b :=
  a.user.swap.force a.toRules a.fixed

lemma paid : D.eleven i j α q u a₂ ⊆ D.paid P Y (triad i j α) b :=
  insert_subset (a.earn ((a.safe.step a.first).step a.endgate).clear a.endgate
    a.fixed_user (by decide)) a.core_paid

lemma size : (D.eleven i j α q u a₂).card = 11 ∧ D.exits q = {u} := by
  have hp := card_pos.mpr (show (D.exits q).Nonempty from ⟨u,a.apex.right⟩)
  have h := (card_le_card a.paid).trans (a.cap a.capacity)
  have hc : (D.eleven i j α q u a₂).card = 7 + (D.exits q).card + (D.exits u).card + 1 := by
    rw [eleven,card_insert_of_notMem a.clear_gate,a.core_cost a.fresh]
  have := a.exits
  exact ⟨by omega,(eq_of_subset_of_card_le
    (show {u} ⊆ D.exits q from singleton_subset_iff.mpr a.apex.right)
    (by rw [card_singleton];omega)).symm⟩

end Opportunity

end QGCT.Quantum.Residual.Frame
