module

public import QGCT.Quantum.RidgeAncestor

/-!
# Two late users preclude a second early first merge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

lemma Root.contacts (a : D.Root k P X Y U q b) : 2 ≤ (D.contacts U q).card := by
  obtain ⟨_,_,g,_,h,_,hg,hh,J⟩ := a
  exact one_lt_card.mpr ⟨g,mem_filter.mpr ⟨hg,feeds J.site.left⟩,
    h,mem_filter.mpr ⟨hh,feeds J.site.right⟩,J.gj⟩

lemma Basin.contact_exit (a : D.Basin k P X Y U V) (hq : q ∈ V) (hg : g ∈ D.contacts U q) :
    q ∈ D.exits g :=
  mem_filter.mpr ⟨(mem_sdiff.mp (a.middle hq)).1,(mem_filter.mp hg).2⟩

lemma Basin.disjoint_inputs (a : D.Basin k P X Y U V) (hq : q ∈ V) (hu : u ∈ V) (hn : q ≠ u) :
    Disjoint (D.contacts U q) (D.contacts U u) := by
  apply disjoint_left.mpr
  intro g hg hh
  obtain ⟨t,_,he⟩ := a.next (mem_filter.mp hg).1
  have h₁ := a.contact_exit hq hg
  have h₂ := a.contact_exit hu hh
  rw [he] at h₁ h₂
  exact hn ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)

namespace Fold

variable (a : D.Fold k P X Y T b U V F g h t q v)

include a

lemma early (hu : u ∈ V) (he : u < v) : D.contacts U u ⊆ U \ D.exits v := by
  intro r hr
  have hr' := (exit_lt (a.contact_exit hu hr)).trans he
  exact mem_sdiff.mpr ⟨(mem_filter.mp hr).1,fun h => hr'.not_ge (exit_lt h).le⟩

lemma unique_root {w : Fin C.size}
    (hu : u ∈ V) (hu' : u < v) (hb : D.Root k P X Y U u b)
    (hw : w ∈ V) (hw' : w < v) (hc : D.Root k P X Y U w b) : u = w := by
  by_contra ne
  have h := card_le_card (union_subset (a.early hu hu') (a.early hw hw'))
  rw [card_union_of_disjoint (a.disjoint_inputs hu hw ne),card_sdiff_of_subset a.trapped,
    a.five] at h
  have := a.leaves
  have := hb.contacts
  have := hc.contacts
  omega

lemma source (hr : r ∈ F ∩ D.marks T) :
    ∃ w u, D.BelowRoot k P X Y U V b w u ∧ r ∈ D.exits u ∧ w < v := by
  obtain ⟨u,hu,h⟩ := a.from_inside (mem_inter.mp hr).1
  obtain ⟨w,hw⟩ := a.ancestor a.same hu
  exact ⟨_,_,hw,h,hw.le.trans_lt ((exit_lt h).trans (a.after hr))⟩

theorem impossible : False := by
  obtain ⟨r,_,hr,_,he⟩ := a.source a.rg
  obtain ⟨l,hl⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hr.2.1.contacts)
  have h₁ := a.contact_exit hr.1 hl
  obtain ⟨i,hi,s,hs,ht⟩ := a.early_returns (mem_filter.mp hl).1 ((exit_lt h₁).trans he)
  obtain ⟨u,w,hu,hu',h₂⟩ := a.source hs
  have eq := a.unique_root hr.1 he hr.2.1 hu.1 h₂ hu.2.1
  exact a.prevent hu hi ht (eq ▸ h₁) hs hu'

end Fold

theorem Pent.terminal (a : D.Pent k P X Y T b U V F)
    (he : D.ExcludesPent k P X Y) (hs : Basin.homogeneous D V b)
    (hc : (F ∩ D.marks T).card ≤ 3) : D.TerminalPair k X Y U V := by
  by_contra hn
  have h := (a.cases he hn).2
  obtain ⟨_,_,_,_,_,hf⟩ := a.fold hs (by omega) (by omega)
  exact hf.impossible

end QGCT.Quantum.Residual.Frame
