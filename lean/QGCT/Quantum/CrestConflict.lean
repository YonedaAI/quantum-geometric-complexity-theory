module

public import QGCT.Quantum.CrestBottleneck

/-!
# Repeated labels on a four-site boundary
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {U V L : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

lemma release_tax (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p)
    (hg : g ∈ F) (hh : h ∈ D.exits g) : h ∈ taxes D P k X Y U V S z := by
  obtain ⟨i,hi,p,hp⟩ := hz g hg
  have he := (safe_front (a.direct hg)).step hh
  have hv := hp.force a.toRules (D.raw P (z i) (mem_singleton_self i))
  exact a.tax (a.gate_out hg hh) he.clear
    (a.earn he.clear hh hv (by decide)) (singleton_subset_iff.mpr hi)
    (fun _ h => by rw [mem_singleton.mp h])

lemma later_tax (hs : S ⊆ D.doubles k X Y)
    (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p)
    (hq : q ∈ taxes D P k X Y U V S z)
    (hc : 1 < (D.contacts F q).card) :
    ∃ h ∈ taxes D P k X Y U V S z, q < h := by
  obtain ⟨g,hg,h,hh,ne⟩ := one_lt_card.mp hc
  obtain ⟨hg,he⟩ := mem_filter.mp hg
  obtain ⟨hh,hf⟩ := mem_filter.mp hh
  have hn := mem_sdiff.mp (mem_filter.mp hq).1
  have hl := (mem_sdiff.mp hn.1).1
  have h₁ : q ∈ D.exits g := mem_filter.mpr ⟨hl,he⟩
  have h₂ : q ∈ D.exits h := mem_filter.mpr ⟨hl,hf⟩
  obtain ⟨i,hi,p,hp⟩ := hz _ hg
  obtain ⟨j,hj,w,hw⟩ := hz _ hh
  obtain ⟨r,hr⟩ := twins_of_double (hs hi) hp.left
  obtain ⟨s,hs'⟩ := twins_of_double (hs hj) hw.left
  obtain ⟨b',J⟩ := a.join (mem_sdiff.mp (hs hi)).1 (mem_sdiff.mp (hs hj)).1
    hr hs' ne h₁ h₂
  have hb : z i = b' := hp.bit J.incoming.choose_spec
  have hc' : z j = b' := hw.bit J.other.choose_spec
  obtain ⟨v,hv,hv'⟩ := a.merged hn.1 (a.direct hg) (a.direct hh) ne he hf
  have he : v ∈ D.exits q := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hv'⟩
  have he' : v ∉ V := fun h => hn.2 ((mem_union.mp (a.prior _ h _ he)).resolve_left
    (fun hu => (mem_sdiff.mp hn.1).2 (a.upper hu)))
  refine ⟨v,a.tax (mem_sdiff.mpr ⟨hv,he'⟩) (J.safe.step he).clear (J.payment he)
    (insert_subset hi (singleton_subset_iff.mpr hj)) ?_,exit_lt he⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|e
  · exact hb
  rw [mem_singleton.mp e,hc']

theorem impossible (hs : S ⊆ D.doubles k X Y) (hf : F.card ≤ 4)
    (hl : S.card ≤ F.card) (h : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i))
    (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p) : False := by
  let L := taxes D P k X Y U V S z
  have h₁ : L.card + 5 < 2*S.card := a.floor hs (hl.trans hf) h hz
  have hu (g) (hg : g ∈ F) : (D.exits g ∩ L).Nonempty := by
    obtain ⟨q,hq⟩ := a.exit (safe_front (a.direct hg)).clear
    exact ⟨q,mem_inter.mpr ⟨hq,a.release_tax hz hg hq⟩⟩
  obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) a.min)
  have hv := card_pos.mpr (hu _ hg)
  have he : 0 < L.card := hv.trans_le (card_le_card inter_subset_right)
  have hh : L ⊆ D.live := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have := D.two_slot (by omega : 4 ≤ F.card) hh hu (fun _ => a.later_tax hs hz)
  omega

theorem collision (hf : F.card ≤ 4) :
    ∃ i ∈ D.doubles k X Y, ∃ g ∈ F, ∃ h ∈ F, D.Twins i g h := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  let _ : Nonempty (Fin n) := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.four];decide)
    exact ⟨i⟩
  choose! f hf' c v hv hp using (fun g (h : g ∈ F) => a.gate_rule h)
  by_contra! hn
  have hi : ∀ {g}, g ∈ F → ∀ {h}, h ∈ F → f g = f h → g = h := by
    intro g hg h hh he
    by_contra ne
    exact hn _ (hf' _ hg) g hg h hh ⟨(hp _ hg).left,he.symm ▸ (hp _ hh).left,ne⟩
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  have inv (i) (hi : i ∈ F.image f) : ∃ g ∈ F, f g = i := mem_image.mp hi
  choose! p hF hr using inv
  refine (a.impossible (S:=F.image f) (z:=fun i => c (p i))
    (image_subset_iff.mpr hf') hf card_image_le ?_ ?_)
  · intro i h
    exact ⟨p i,hF i h,by have := (hp _ (hF i h)).left; rwa [hr i h] at this⟩
  intro g hg
  have ht := mem_image_of_mem f hg
  have he := hi (hF _ ht) hg (hr _ ht)
  exact ⟨f g,ht,.gate (v g),by rw [he];exact hp _ hg⟩

end Quad

end QGCT.Quantum.Residual.Frame
