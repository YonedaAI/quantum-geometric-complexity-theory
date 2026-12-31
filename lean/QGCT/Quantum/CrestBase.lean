module

public import QGCT.Quantum.CrestSmall

/-!
# The first merge and a single-leaf extension
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {U V : Finset (Fin C.size)} {r s t l : Fin C.size}

open scoped Classical

def Root (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U : Finset (Fin C.size)) (q : Fin C.size) (b : Bool) :=
  ∃ i j g r h s, g ∈ U ∧ h ∈ U ∧ D.Join k P X Y i j g r h s q b

def Arm (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U : Finset (Fin C.size)) (q u : Fin C.size) (b : Bool) :=
  ∃ i t l, t ∈ U ∧ i ∈ D.selected k X Y ∧ D.Twins i t l ∧
    (∃ w, D.Pair t b (.input i) w) ∧ D.Pair u (!b) (.gate t) (.gate q)

lemma Root.safe (a : D.Root k P X Y U q b) : D.Safe Y 4 q := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := a
  exact h.safe

lemma Arm.safe (a : D.Arm k X Y U q u b) : D.Safe Y 4 u := by
  obtain ⟨_,_,_,_,hs,ht,_,hp⟩ := a
  exact (safe_reader hs ht.first).step hp.left

lemma Arm.after (a : D.Arm k X Y U q u b) : u ∈ D.exits q := by
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := a
  exact hp.right

lemma Regular.terminal_size (a : D.Regular k P X Y) (hc : D.Clear Y q)
    (he : D.exits q ⊆ D.frontline k X Y) : 2 ≤ (D.exits q).card := by
  obtain ⟨v,hv⟩ := a.exit hc
  obtain ⟨i,hi,r,hr⟩ := front (he hv)
  by_contra! hn
  exact a.toRules.private_source hi hr (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hv) (by simp;omega)).symm

namespace Small

variable (a : D.Small k P X Y U V)

include a

lemma ordered : ∃ q u v, V = {q,u,v} ∧ q < u ∧ u < v := by
  have h := card_pos.mp (show 0 < V.card by rw [a.three];decide)
  let q := V.min' h
  have hq : q ∈ V := min'_mem V h
  have h₂ : (V.erase q).card = 2 := by rw [card_erase_of_mem hq,a.three]
  obtain ⟨u,v,ne,he⟩ := card_eq_two.mp h₂
  have hlt (t) (ht : t ∈ ({u,v} : Finset _)) : q < t := by
    rw [← he] at ht
    obtain ⟨hn,hm⟩ := mem_erase.mp ht
    exact lt_of_le_of_ne (min'_le _ _ hm) hn.symm
  have eq : V = {q,u,v} := by rw [← he,insert_erase hq]
  rcases lt_or_gt_of_ne ne with e|e
  · exact ⟨_,_,_,eq,hlt _ (by simp),e⟩
  exact ⟨q,v,u,by rw [eq,pair_comm u v],hlt _ (by simp),e⟩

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
  obtain ⟨c,hc⟩ := a.toRules.two ((safe_front (a.direct ht)).step h₁).clear.mass h₁
    (mem_filter.mpr ⟨hl,hq'⟩) (fun h => h₂ (Wire.gate.inj h.symm))
  rw [hc.bit hs] at hc
  exact ⟨q,hq,b,i,t,r,ht,hi,hr,⟨w,hb⟩,hc⟩

end Small

end QGCT.Quantum.Residual.Frame
