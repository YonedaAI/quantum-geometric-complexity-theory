module

public import QGCT.Quantum.RidgeOccupy

/-!
# Retiring the entire component when the boundary controls can be fixed
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {z : BitString n} {g h q : Fin C.size} {p w : Wire n C.size}
    {c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {U V L M : Finset (Fin C.size)} {r : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

lemma lost (hs : S ⊆ D.doubles k X Y)
    (hf : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i)) :
    (U ∩ D.marks S).card ≤ (F ∩ D.marks T).card := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! p hp hr using hf
  let _ : Nonempty (Fin n) := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.size];decide)
    exact ⟨i⟩
  have pick (g) (hg : g ∈ U ∩ D.marks S) : ∃ i ∈ S, g ∈ D.readers (.input i) :=
    mem_biUnion.mp (mem_inter.mp hg).2
  choose! r hr₁ hr₂ using pick
  apply card_le_card_of_injOn (fun g => p (r g))
  · intro g hg
    have hi := hr₁ g hg
    have ht : r g ∈ T := a.labels.symm ▸ origin (hs hi) (mem_inter.mp hg).1 (hr₂ _ hg)
    exact mem_inter.mpr ⟨hp _ hi,mem_biUnion.mpr ⟨_,ht,hr _ hi⟩⟩
  intro g hg h hh he
  change p (r g) = p (r h) at he
  have hi := hr₁ g hg
  have hj := hr₁ h hh
  have ex : r g = r h := independent.single a.toRegular.independent (hs hi) (hs hj)
    (hr _ hi) (he.symm ▸ hr _ hj)
  exact a.unique_leaf _ (hs hi) _ (mem_inter.mp hg).1 _ (mem_inter.mp hh).1
    (hr₂ _ hg) (ex ▸ hr₂ _ hh)

omit a in
def taxes (D : Frame C A π) (P k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (U V : Finset (Fin C.size)) (S : Finset (Fin n))
    (z : BitString n) :=
  (D.rest k X Y \ V).filter fun g =>
    D.Clear Y g ∧ D.Facile P S z (U ∪ V) g

end Fringe

namespace Halo

open Fringe (taxes)

variable (a : D.Halo k P X Y T U V F)

include a

lemma tax {R : Finset (Fin n)} (hg : g ∈ D.rest k X Y \ V)
    (hc : D.Clear Y g) (he : g ∈ D.paid P Y R c)
    (hr : R ⊆ S) (hz : ∀ i ∈ R, z i = c) : g ∈ taxes D P k X Y U V S z := by
  refine mem_filter.mpr ⟨hg,hc,(mem_filter.mp he).2.2.facile hr hz ?_ (D.mass_live hc.mass)⟩
  exact fun _ hq e => a.free hg e hq

end Halo

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

theorem floor (hs : S ⊆ D.doubles k X Y) (hc : S.card ≤ 6)
    (hf : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i))
    (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p) :
    (taxes D P k X Y U V S z).card + 9 < 2*S.card + (F ∩ D.marks T).card := by
  let L := taxes D P k X Y U V S z
  let M := D.marks S \ U
  let W := U ∪ V
  have hsub : F ⊆ M := by
    intro g hg
    obtain ⟨i,hi,_,h⟩ := hz _ hg
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hi,h.left⟩,a.outside_inputs hg⟩
  have he : S.Nonempty := by
    obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) a.min)
    obtain ⟨i,hi,_⟩ := hz _ hg
    exact ⟨_,hi⟩
  have h₁ : Disjoint M L := disjoint_right.mpr fun _ hl hm =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hl).1).1).2 (marked_front hs (mem_sdiff.mp hm).1)
  have h₂ : Disjoint (M ∪ L) W := by
    apply disjoint_union_left.mpr
    constructor
    · apply disjoint_left.mpr
      intro g hg hw
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hg
      exact a.below_clear ((mem_union.mp hw).resolve_left hn) (marked_front hs hh)
    apply disjoint_left.mpr
    intro g hg hw
    have h := mem_sdiff.mp (mem_filter.mp hg).1
    exact (mem_sdiff.mp h.1).2 (a.direct ((mem_union.mp hw).resolve_right h.2))
  have hp : ∀ g ∈ M ∪ L, (g ∈ D.mass ∧ g ∉ Y) ∧ D.Facile P S z W g := by
    intro g hg
    rcases mem_union.mp hg with h|h
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      have hd := marked_front hs hm
      have hu := (safe_front hd).clear
      refine ⟨⟨hu.mass,hu.free⟩,?_⟩
      by_cases he : g ∈ F
      · obtain ⟨i,hi,w,hw⟩ := hz g he
        have hfx := hw.force a.toRules (D.raw P (z i) (mem_singleton_self i))
        exact hfx.facile (by decide) (singleton_subset_iff.mpr hi)
          (fun _ h => by rw [mem_singleton.mp h])
      obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hm
      have hl := a.toRules.direct hu hr (mem_singleton_self i) (z i)
      refine (mem_filter.mp hl).2.2.facile (singleton_subset_iff.mpr hi)
        (fun _ h => by rw [mem_singleton.mp h]) ?_ (D.mass_live hu.mass)
      intro q hq he'
      have hm := (mem_union.mp (a.interior_exits hq he')).resolve_left he
      exact a.below_clear ((mem_union.mp hm).resolve_left hn) hd
    obtain ⟨hu,hv⟩ := (mem_filter.mp h).2
    exact ⟨⟨hu.mass,hu.free⟩,hv⟩
  have hw : W.card = 9 := by unfold W;rw [card_union_of_disjoint a.disjoint,a.five,a.four]
  have hL : D.Layers 9 (M ∪ L) W := layers_nine hw.le fun g hg =>
    (a.interior_exits hg).trans (union_subset_union (hsub.trans subset_union_left) le_rfl)
  have hv := (a.wide.restrict (show P ≤ 8*P by omega)).priced_large
    (fun _ h => active_selected (mem_sdiff.mp (hs h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (hs h)).1) hc
    hp (fun _ h => a.internal_clear h) h₂ hL he
  rw [card_union_of_disjoint h₁] at hv
  have ht := independent.count a.toRegular.independent hs
  have h₃ := card_sdiff_add_card_inter (D.marks S) U
  rw [inter_comm] at h₃
  have := a.lost hs hf
  change L.card + 9 < _
  unfold M at hv
  omega

end Fringe

end QGCT.Quantum.Residual.Frame
