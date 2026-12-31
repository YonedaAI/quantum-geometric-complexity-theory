module

public import QGCT.Quantum.SpireCompanion

/-!
# One protected marker recovers the fourth payment
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {Y Z : Finset (Fin C.size)} {r s t l : Fin C.size} {α β : Fin n} {a₁ a₂ a₃ : Fin C.size}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

namespace Opportunity

variable (a : D.Opportunity k P X Y i j α β g r h s t l q u v a₁ a₂ b)

include a

theorem offer (hh : D.heavy k ⊆ Y) :
    ∃ a₃ F, D.Packet k P (triad i j α) {β} (D.eleven i j α q u a₂) {a₃}
      (fun _ => b) F (fun _ => a₃) ∧
      Disjoint X (triad i j α ∪ {β}) ∧
      Disjoint Y (D.eleven i j α q u a₂ ∪ {a₃}) := by
  obtain ⟨F,hu,hv,he⟩ := a.edits
  let Z := D.eleven i j α q u a₂
  have hcase (g) (hg : g ∈ Z) (hne : g ≠ a₁) : Wire.input β ∉ (F g).deps := by
    intro h
    have hh : g ∈ D.readers (.input β) := mem_filter.mpr
      ⟨D.mass_live (mem_filter.mp (a.paid hg)).1,(he _ hg).1 h⟩
    rw [a.toRules.twins a.label a.twins] at hh
    have eq := (mem_insert.mp hh).resolve_right (notMem_singleton.mpr hne)
    subst g
    rw [hu] at h
    exact notMem_empty _ h
  have path : ∃ m ∉ Z, m ∉ Y ∧ D.Passage k Z F β m := by
    have hs := safe_reader a.label a.twins.second
    obtain ⟨p,hp⟩ := a.other a.label a.twins a.user
    by_cases hn : a₁ ∈ Z
    · obtain ⟨m,hm⟩ := a.exit hs.clear
      obtain ⟨w,hc⟩ := a.successor a.label a.twins.swap hp hm
      refine ⟨m,a.future hn hm,(hs.step hm).clear.free,active_selected a.label,
        affordable a.label,_,w,_,hc,Or.inr ⟨a₁,hn,rfl,?_,hv hn,
        a.only_exit a.label a.twins.swap hm,?_,hs.clear.out,hcase⟩⟩
      · rw [a.toRules.twins a.label a.twins]
        exact insert_subset a.member (singleton_subset_iff.mpr hn)
      by_contra! h
      exact hs.clear.free (hh (mem_filter.mpr ⟨hs.live,lt_of_lt_of_le h (Nat.le_add_right _ _)⟩))
    refine ⟨a₁,hn,hs.clear.free,active_selected a.label,affordable a.label,_,p,_,hp,
      Or.inl ⟨rfl,?_,fun _ h => hcase _ h (ne_of_mem_of_not_mem h hn)⟩⟩
    rw [a.toRules.twins a.label a.twins]
    exact insert_subset (mem_insert_of_mem a.member) (by simp)
  obtain ⟨m,hm,hn,hp⟩ := path
  refine ⟨m,F,⟨fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1,
    disjoint_singleton_right.mpr a.away,disjoint_singleton_right.mpr hm,
    a.paid.trans (filter_subset _ _),by rw [card_singleton,a.toFork.size],
    by rw [card_singleton,a.size.1],by simp,fun _ _ => mem_singleton_self _,
    ?_,he,?_⟩,?_,?_⟩
  · intro i hi j hj _
    exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
  · intro i hi
    rw [mem_singleton.mp hi]
    exact hp
  · exact disjoint_union_right.mpr ⟨disjoint_right.mpr
      (fun _ h => unassigned (mem_sdiff.mp (a.targets h)).1),
      disjoint_singleton_right.mpr (unassigned a.label)⟩
  exact disjoint_union_right.mpr ⟨disjoint_right.mpr
    (fun _ h => (mem_filter.mp (a.paid h)).2.1),disjoint_singleton_right.mpr hn⟩

end Opportunity

end QGCT.Quantum.Residual.Frame
