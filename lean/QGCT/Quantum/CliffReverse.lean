module

public import QGCT.Quantum.CliffCut

/-!
# A reverse inequality for a chosen set of boundary gates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {z : BitString n} {g h q v : Fin C.size} {p w : Wire n C.size}
    {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {f : Form (Wire n C.size)}
    {U V L : Finset (Fin C.size)} {B : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

open Fringe (taxes)

/-- If the closed region is large enough then two boundary sites must
read the same input. -/
theorem repeated (hw : W ⊆ U ∪ V) (hc : ∀ g ∈ W, D.exits g ⊆ B ∪ W)
    (hB : B ⊆ F) (h₀ : B.Nonempty) (hf : B.card ≤ 6) (h : 4*B.card + 3 ≤ 3*W.card+2 ∨
      exclusive D T W B ∧ 4*B.card ≤ 3*W.card+2) :
    D.Repeated k X Y B := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  let _ : Nonempty (Fin n) := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.size];decide)
    exact ⟨i⟩
  choose! f hf' c v hv hp using (fun g (h : g ∈ B) => a.gate_rule (hB h))
  by_contra hn
  have hi : ∀ {g}, g ∈ B → ∀ {h}, h ∈ B → f g = f h → g = h := by
    intro g hg h hh he
    by_contra ne
    exact hn ⟨_,hf' _ hg,g,hg,h,hh,(hp _ hg).left,he.symm ▸ (hp _ hh).left,ne⟩
  have inv (i) (hi : i ∈ B.image f) : ∃ g ∈ B, f g = i := mem_image.mp hi
  choose! p hF hr using inv
  let z := fun i => c (p i)
  let S := B.image f
  let L := taxes D P k X Y U V S z
  have hs : S ⊆ D.doubles k X Y := image_subset_iff.mpr hf'
  have h₁ : S.card ≤ B.card := card_image_le
  have h₂ : ∀ i ∈ S, ∃ g ∈ B, g ∈ D.readers (.input i) := by
    intro i h
    exact ⟨p i,hF i h,by have := (hp _ (hF i h)).left; rwa [hr i h] at this⟩
  have hz : ∀ g ∈ B, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p := by
    intro g hg
    have ht := mem_image_of_mem f hg
    have he := hi (hF _ ht) hg (hr _ ht)
    exact ⟨f g,ht,.gate (v g),by unfold z;rw [he];exact hp _ hg⟩
  have h₃ : W.card + L.card < 2*S.card + (D.marks S ∩ W).card :=
    a.cut hw hc hB hs (h₀.image _) (h₁.trans hf) hz
  have hu (g) (hg : g ∈ B) : (D.exits g ∩ L).Nonempty := by
    obtain ⟨q,hq⟩ := a.exit (safe_front (a.fresh (hB hg))).clear
    exact ⟨q,mem_inter.mpr ⟨hq,a.release_tax hB hz hg hq⟩⟩
  have hh : L ⊆ D.live := (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hd : Disjoint B L := disjoint_right.mpr fun _ h hf =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2 (a.fresh (hB hf))
  have := D.occupied hh hd hu (fun _ => a.later_tax hB hs hz)
  obtain ⟨hl,hn⟩ := a.loss hw hs hB h₂
  rcases h with h|⟨he,h⟩
  · omega
  have := hn he
  omega

lemma distinct_color (h : ∀ g ∈ B, ∃ i p, D.Pair g b (.input i) p) :
    ¬D.Repeated k X Y B := by
  rintro ⟨i,hi,g,hg,q,hq,ht⟩
  obtain ⟨c,w,hp⟩ := a.pair (mem_sdiff.mp hi).1 ht
  obtain ⟨_,he⟩ := a.other (mem_sdiff.mp hi).1 ht hp
  obtain ⟨_,_,hm⟩ := h _ hg
  obtain ⟨_,_,hn⟩ := h _ hq
  have := (hp.bit hm).trans (he.bit hn).symm
  cases c <;> cases this

end Six

end QGCT.Quantum.Residual.Frame
