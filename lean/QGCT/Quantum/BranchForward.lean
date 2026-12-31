module

public import QGCT.Quantum.BranchPrune

/-!
# A saturated merge can have at most two users
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {r s t : Fin C.size}

open scoped Classical

def independent (D : Frame C A π) (k : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop :=
  ∀ {i j g r s}, i ∈ D.selected k X Y → j ∈ D.selected k X Y →
    D.Twins i g r → D.Twins j g s → i = j

lemma double_of_twins (hi : i ∈ D.selected k X Y) (hr : D.Twins i g r) :
    i ∈ D.doubles k X Y :=
  mem_sdiff.mpr ⟨hi,fun h => (one_lt_card.mpr ⟨_,hr.first,_,hr.second,hr.ne⟩).not_ge
    (mem_filter.mp h).2⟩

lemma front_of_twins (hi : i ∈ D.selected k X Y) (hr : D.Twins i g r) :
    g ∈ D.frontline k X Y :=
  mem_biUnion.mpr ⟨i,double_of_twins hi hr,hr.first⟩

lemma Rules.external (a : D.Rules P X Y) (hg : g ∈ D.frontline k X Y)
    (hh : h ∈ D.exits g) : h ∈ D.rest k X Y := by
  obtain ⟨i,hi,r,hr⟩ := front hg
  have hu := a.only_exit hi hr hh
  refine mem_sdiff.mpr ⟨live_exit hh,?_⟩
  intro h
  obtain ⟨j,hj,s,hs⟩ := front h
  exact a.private_source hj hs hu

namespace Join

variable (J : D.Join k P X Y i j g r h s q b)

include J

lemma begins : g ∈ D.frontline k X Y := front_of_twins J.left J.first

lemma remaining : q ∈ D.rest k X Y := J.toRules.external J.begins J.site.left

lemma fixed : D.FixedAt P {i,j} b 3 (.gate q) b := by
  obtain ⟨_,hg⟩ := J.incoming
  obtain ⟨_,hh⟩ := J.other
  exact J.site.constant J.toRules (hg.force J.toRules (D.raw P b (mem_insert_self i {j})))
    (hh.force J.toRules (D.raw P b (show j ∈ ({i,j} : Finset _) by simp)))

lemma outside_initial (ht : u ∈ D.exits q) : u ∉ ({g,r,h,s,q} : Finset _) := by
  have hl := exit_lt ht
  simp [hl.ne',((exit_lt J.site.left).trans hl).ne',((exit_lt J.site.right).trans hl).ne',
    ne_of_mem_of_not_mem ht J.no_return,ne_of_mem_of_not_mem ht J.swap.no_return]

lemma payment (ht : u ∈ D.exits q) : u ∈ D.paid P Y {i,j} b :=
  J.toRules.earn (J.safe.step ht).clear ht J.fixed (by decide)

lemma seven (hu : u ∈ D.exits q) (hv : v ∈ D.exits q) (ne : u ≠ v) :
    D.paid P Y {i,j} b = {u,v,g,r,h,s,q} := by
  have hs : ({i,j} : Finset (Fin n)).card ≤ 2 := card_le_two
  have hx : Disjoint X {i,j} := by simp [unassigned J.left,unassigned J.right]
  have hh : {u,v,g,r,h,s,q} ⊆ D.paid P Y {i,j} b := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨J.payment hu,J.payment hv,
      J.toRules.direct (safe_reader J.left J.first.first).clear J.first.first (by simp) b,
      J.toRules.direct (safe_reader J.left J.first.second).clear J.first.second (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.first).clear J.second.first (by simp) b,
      J.toRules.direct (safe_reader J.right J.second.second).clear J.second.second (by simp) b,
      (Saved.fixed J.fixed (by decide)).mem J.safe.clear⟩
  have h₁ : u ∉ ({v,g,r,h,s,q} : Finset _) := fun e =>
    J.outside_initial hu ((mem_insert.mp e).resolve_left ne)
  apply (eq_of_subset_of_card_le hh _).symm
  have hc : ({u,v,g,r,h,s,q} : Finset _).card = 7 := by
    rw [card_insert_of_notMem h₁,card_insert_of_notMem (J.outside_initial hv)]
    simp [J.first.ne,J.second.ne,J.gj,J.gs,J.rh,J.rs,(exit_lt J.site.left).ne,
      (exit_lt J.site.right).ne,J.qr.symm,J.swap.qr.symm]
  rcases J.toRules.limit (insert_subset (active_selected J.left) (singleton_subset_iff.mpr
    (active_selected J.right))) hx hs b with h|h
  · omega
  simp [h]

lemma two_users (hu : u ∈ D.exits q) (hv : v ∈ D.exits q) (ne : u ≠ v) :
    D.exits q = {u,v} := by
  apply Subset.antisymm _ (insert_subset hu (singleton_subset_iff.mpr hv))
  intro t ht
  have hm := J.payment ht
  rw [J.seven hu hv ne] at hm
  have hn := J.outside_initial ht
  simp only [mem_insert,mem_singleton] at hn hm ⊢
  tauto

end Join

end QGCT.Quantum.Residual.Frame
