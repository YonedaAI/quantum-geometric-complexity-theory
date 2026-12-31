module

public import QGCT.Quantum.RidgeCases

/-!
# The first merge, one-input extensions and two-input mergers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {U V : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

namespace Five

variable (a : D.Five k P X Y U V)

include a

lemma root (hq : q ∈ V) (hc : (D.contacts V q).card = 0) :
    ∃ b, D.Root k P X Y U q b := by
  have h := a.filled q hq
  obtain ⟨g,hg,t,ht,ne⟩ := one_lt_card.mp (show 1 < (D.contacts U q).card by omega)
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  have hl := (mem_sdiff.mp (a.middle hq)).1
  obtain ⟨i,hi,r,hr⟩ := front (a.direct hg)
  obtain ⟨j,hj,s,hs⟩ := front (a.direct ht)
  obtain ⟨b,hb⟩ := a.join hi hj hr hs ne (mem_filter.mpr ⟨hl,hg'⟩)
    (mem_filter.mpr ⟨hl,ht'⟩)
  exact ⟨b,i,j,g,r,t,s,hg,ht,hb⟩

lemma arm (hu : u ∈ V) (hc : (D.contacts V u).card = 1) :
    ∃ q ∈ V, ∃ b, D.Arm k X Y U q u b := by
  have h := a.filled u hu
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (D.contacts V u).card by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (D.contacts U u).card by omega)
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  have hl := (mem_sdiff.mp (a.middle hu)).1
  have h₁ : u ∈ D.exits t := mem_filter.mpr ⟨hl,ht'⟩
  have h₂ : t ≠ q := ne_of_mem_of_not_mem ht (disjoint_right.mp a.disjoint hq)
  obtain ⟨i,hi,r,hr⟩ := front (a.direct ht)
  obtain ⟨b,w,hb⟩ := a.pair hi hr
  obtain ⟨_,hs⟩ := a.successor hi hr hb h₁
  obtain ⟨c,hc⟩ := a.two ((safe_front (a.direct ht)).step h₁).clear.mass h₁
    (mem_filter.mpr ⟨hl,hq'⟩) (fun h => h₂ (Wire.gate.inj h.symm))
  rw [hc.bit hs] at hc
  exact ⟨q,hq,b,i,t,r,ht,hi,hr,⟨w,hb⟩,hc⟩

lemma merge (hv : v ∈ V) (hc : (D.contacts V v).card = 2) :
    ∃ q ∈ V, ∃ u ∈ V, q ≠ u ∧ ∃ b, D.Pair v b (.gate q) (.gate u) := by
  obtain ⟨q,hq,u,hu,ne⟩ := one_lt_card.mp (show 1 < (D.contacts V v).card by omega)
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  have hl := (mem_sdiff.mp (a.middle hv)).1
  exact ⟨_,hq,_,hu,ne,a.two (a.clear hv).mass (mem_filter.mpr ⟨hl,he⟩)
    (mem_filter.mpr ⟨hl,hh⟩) (fun e => ne (Wire.gate.inj e.symm))⟩

lemma starts : ∃ q ∈ V, (D.contacts V q).card = 0 := by
  obtain ⟨q,hq,hm⟩ := exists_min_image V id (card_pos.mp (by rw [a.four];decide))
  refine ⟨_,hq,card_eq_zero.mpr (eq_empty_of_forall_notMem fun g hg => ?_)⟩
  exact (exit_lt (show q ∈ D.exits g from
    mem_filter.mpr ⟨(mem_sdiff.mp (a.middle hq)).1,(mem_filter.mp hg).2⟩)).not_ge
      (hm _ (mem_filter.mp hg).1)

lemma terminals (hv : v ∈ V) (hm : ∀ g ∈ V, g ≤ v) :
    D.exits v ⊆ D.frontline k X Y :=
  (a.terminal hv hm).trans (sdiff_subset.trans inter_subset_left)

end Five

lemma Root.beyond (a : D.Root k P X Y U q b) (hr : D.Basin k P X Y U V) :
    ∃ t ∈ V, t ∈ D.exits q := by
  obtain ⟨_,_,_,_,_,_,hg,hh,h⟩ := a
  obtain ⟨t,ht,he⟩ := hr.merged h.remaining (hr.direct hg) (hr.direct hh) h.gj
    (feeds h.site.left) (feeds h.site.right)
  have hq : t ∈ D.exits q := mem_filter.mpr ⟨(mem_sdiff.mp ht).1,he⟩
  exact ⟨_,hr.closed _ (hr.users _ hg h.site.left) _ hq ht,hq⟩

lemma Root.clean (a : D.Root k P X Y U q b) (hr : D.Basin k P X Y U V)
    (hg : g ∈ V) (he : q ∈ D.exits g) : False := by
  obtain ⟨_,_,_,_,_,_,hu,hv,h⟩ := a
  have hm := feeds he
  rw [h.site.deps] at hm
  simp only [mem_insert,mem_singleton,Wire.gate.injEq] at hm
  rcases hm with rfl|rfl
  · exact disjoint_left.mp hr.disjoint hu hg
  exact disjoint_left.mp hr.disjoint hv hg

end QGCT.Quantum.Residual.Frame
