module

public import QGCT.Quantum.CliffFar

/-!
# Two guaranteed extra payments from a returning boundary reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)} {r t : Fin C.size}
    {B : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Shade

variable (a : D.Shade k P X Y T U V F S b L M B)

include a

omit a in
def distant (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (S : Finset (Fin n)) (b : Bool) (U V M B : Finset (Fin C.size)) :=
  (Quad.extra D P Y S b M B).filter fun g => ∀ r ∈ U ∪ V, g ∉ D.exits r

lemma remote (hu : u ∈ D.rest k X Y \ V) (he : u ∈ D.paid (8*P) Y S b) :
    u ∈ distant D P Y S b U V M B := by
  have hv := mem_sdiff.mp hu
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,notMem_union.mpr ⟨?_,fun h => hv.2 (a.sites h)⟩⟩,?_⟩
  · exact fun h => (mem_sdiff.mp hv.1).2 (a.front h)
  exact fun _ h e => a.free hu e h

lemma successor_paid (hg : g ∈ B) (hu : u ∈ D.exits g)
    (hf : D.FixedAt (8*P) S b 3 (.gate g) b) :
    u ∈ distant D P Y S b U V M B :=
  a.remote (a.gate_out (a.outer hg) hu)
    (a.grade.earn ((safe_front (a.fresh (a.outer hg))).step hu).clear hu hf (by decide))

lemma second_paid (hg : g ∈ B) (hu : u ∈ D.exits g)
    (hf : D.FixedAt (8*P) S b 4 (.gate u) b) :
    ∃ t ∈ distant D P Y S b U V M B, u < t := by
  have hq := a.gate_out (a.outer hg) hu
  have hsafe := (safe_front (a.fresh (a.outer hg))).step hu
  obtain ⟨r,hr,hn⟩ := a.other_user hsafe.clear
  have hv : ∀ q ∈ U ∪ V, r ∉ D.exits q := fun _ h => a.far_user hq hr h
  have hv' : r ∉ V := fun h => hn (a.foreign hq hr (L:=V) h subset_union_right)
  by_cases hm : r ∈ D.marks S
  swap
  · have hb : r ∉ B := by
      intro h
      obtain ⟨q,hq,he⟩ := a.direct_use _ h
      exact hv _ (mem_union_right _ (a.sites hq)) he
    exact ⟨r,mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.grade.earn (hsafe.step hr).clear hr hf (by decide),
      notMem_union.mpr ⟨notMem_union.mpr ⟨hm,hb⟩,fun h => hv' (a.sites h)⟩⟩,hv⟩,exit_lt hr⟩
  have hd := marked_front a.selected hm
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hm
  obtain ⟨_,hp⟩ := a.two (safe_front hd).clear.mass hr he (by simp)
  have hfx := hp.constant a.grade hf (D.raw _ _ hi)
  obtain ⟨t,ht⟩ := a.exit (safe_front hd).clear
  have hrest : t ∈ D.rest k X Y \ V := by
    refine mem_sdiff.mpr ⟨a.toRules.external hd ht,?_⟩
    intro h
    exact hv' ((mem_union.mp (a.prior h ht)).resolve_left hn)
  exact ⟨_,a.remote hrest (a.grade.earn ((safe_front hd).step ht).clear ht hfx (by decide)),
    (exit_lt hr).trans (exit_lt ht)⟩

lemma two_paid (hg : g ∈ B ∩ D.marks S) :
    2 ≤ (distant D P Y S b U V M B).card := by
  obtain ⟨hg,hm⟩ := mem_inter.mp hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hm
  obtain ⟨r,hr,_,hp⟩ := a.polarity _ hi
  have hs := (mem_sdiff.mp (a.selected hi)).1
  have hn : g ≠ r := fun e => a.outside_inputs (a.outer hg) (e.symm ▸ a.leaves hr)
  have ht : D.Twins i g r := ⟨he,hp.left,hn⟩
  obtain ⟨_,hh⟩ := a.other hs ht.swap hp
  obtain ⟨v,hv,hg'⟩ := a.direct_use _ hg
  have hd := safe_front (a.fresh (a.outer hg))
  obtain ⟨_,hc⟩ := a.two hd.clear.mass he hg' (by simp)
  rw [hc.bit hh] at hc
  have hfx := hc.constant a.grade (D.raw _ _ hi) (a.priced _ (mem_union_right _ hv))
  obtain ⟨u,hu⟩ := a.exit hd.clear
  have h₁ := a.successor_paid hg hu hfx
  obtain ⟨_,hq⟩ := a.successor hs ht hc hu
  rw [Bool.not_not] at hq
  obtain ⟨t,ht',h₂⟩ := a.second_paid hg hu (hq.force a.grade hfx)
  exact one_lt_card.mpr ⟨u,h₁,t,ht',h₂.ne⟩

end Shade

end QGCT.Quantum.Residual.Frame
