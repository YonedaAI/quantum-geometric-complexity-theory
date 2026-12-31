module

public import QGCT.Quantum.RidgeRetire

/-!
# Five direct readers and nine discarded gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {U V L : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Halo

variable (a : D.Halo k P X Y T U V F)

include a

open Fringe (taxes)

variable {B : Finset (Fin C.size)}

lemma release_tax (hB : B ⊆ F) (hz : ∀ g ∈ B, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p)
    (hg : g ∈ B) (hh : h ∈ D.exits g) : h ∈ taxes D P k X Y U V S z := by
  obtain ⟨i,hi,p,hp⟩ := hz g hg
  have he := (safe_front (a.fresh (hB hg))).step hh
  have hv := hp.force a.toRules (D.raw P (z i) (mem_singleton_self i))
  exact a.tax (a.gate_out (hB hg) hh) he.clear
    (a.earn he.clear hh hv (by decide)) (singleton_subset_iff.mpr hi)
    (fun _ h => by rw [mem_singleton.mp h])

lemma later_tax (hB : B ⊆ F) (hs : S ⊆ D.doubles k X Y)
    (hz : ∀ g ∈ B, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p)
    (hq : q ∈ taxes D P k X Y U V S z)
    (hc : 1 < (D.contacts B q).card) :
    (D.exits q ∩ taxes D P k X Y U V S z).Nonempty := by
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
  obtain ⟨v,hv,hv'⟩ := a.merged hn.1 (a.fresh (hB hg)) (a.fresh (hB hh)) ne he hf
  have he : v ∈ D.exits q := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hv'⟩
  have he' : v ∉ V := fun h => hn.2 ((mem_union.mp (a.prior h he)).resolve_left
    (fun hu => (mem_sdiff.mp hn.1).2 (a.direct hu)))
  refine ⟨v,mem_inter.mpr ⟨he,a.tax (mem_sdiff.mpr ⟨hv,he'⟩) (J.safe.step he).clear (J.payment he)
    (insert_subset hi (singleton_subset_iff.mpr hj)) ?_⟩⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|e
  · exact hb
  rw [mem_singleton.mp e,hc']

end Halo

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

theorem impossible (hs : S ⊆ D.doubles k X Y) (hf : F.card ≤ 5)
    (hr : 2*F.card+(F ∩ D.marks T).card ≤ 13)
    (hl : S.card ≤ F.card) (h : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i))
    (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p) : False := by
  let L := taxes D P k X Y U V S z
  have h₁ : L.card + 9 < 2*S.card + (F ∩ D.marks T).card :=
    a.floor hs (hl.trans (hf.trans (by decide))) h hz
  have hu (g) (hg : g ∈ F) : (D.exits g ∩ L).Nonempty := by
    obtain ⟨q,hq⟩ := a.exit (safe_front (a.fresh hg)).clear
    exact ⟨q,mem_inter.mpr ⟨hq,a.release_tax le_rfl hz hg hq⟩⟩
  have hh : L ⊆ D.live := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hd : Disjoint F L := disjoint_right.mpr fun _ h hf =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2 (a.fresh hf)
  have := D.occupied hh hd hu (fun _ => a.later_tax le_rfl hs hz)
  have h₂ : (F ∩ D.marks T).card ≤ F.card := card_le_card inter_subset_left
  omega

theorem collision (hf : F.card ≤ 5)
    (hb : 2*F.card+(F ∩ D.marks T).card ≤ 13) :
    ∃ i ∈ D.doubles k X Y, ∃ g ∈ F, ∃ h ∈ F, D.Twins i g h := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  let _ : Nonempty (Fin n) := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.size];decide)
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
    (image_subset_iff.mpr hf') hf hb card_image_le ?_ ?_)
  · intro i h
    exact ⟨p i,hF i h,by have := (hp _ (hF i h)).left; rwa [hr i h] at this⟩
  intro g hg
  have ht := mem_image_of_mem f hg
  have he := hi (hF _ ht) hg (hr _ ht)
  exact ⟨f g,ht,.gate (v g),by rw [he];exact hp _ hg⟩

lemma paired (hf : F.card = 2) : D.TerminalPair k X Y U V := by
  obtain ⟨v,hv,hm⟩ := exists_max_image V id (card_pos.mp (by rw [a.four];decide))
  have hsub : D.exits v ⊆ F := a.border.symm ▸ a.terminal hv hm
  have h₁ := a.terminal_size (a.clear hv) (hsub.trans a.fresh)
  have h₂ : D.exits v = F := eq_of_subset_of_card_le hsub (by omega)
  have h₃ : (F ∩ D.marks T).card ≤ F.card := card_le_card inter_subset_left
  obtain ⟨i,hi,g,hg,h,hh,he⟩ := a.collision (by omega) (by omega)
  have h₄ : D.readers (.input i) = F := by
    rw [a.twins (mem_sdiff.mp hi).1 he]
    exact eq_of_subset_of_card_le (insert_subset hg (singleton_subset_iff.mpr hh))
      (by rw [card_pair he.ne,hf])
  refine ⟨a.five.le,a.four.le,fun _ h => a.clear h,_,hv,hm,i,hi,by rw [h₄,h₂],?_⟩
  intro u hu
  rw [h₄,union_comm]
  exact a.interior_exits (mem_union_right _ hu)

end Fringe

end QGCT.Quantum.Residual.Frame
