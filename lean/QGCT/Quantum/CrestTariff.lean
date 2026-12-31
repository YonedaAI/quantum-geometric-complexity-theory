module

public import QGCT.Quantum.CrestRemnant

/-!
# An inequality for simultaneous boundary assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {z : BitString n} {g h q : Fin C.size} {p w : Wire n C.size}
    {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {U V L M : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

omit a in
def taxes (D : Frame C A π) (P k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (U V : Finset (Fin C.size)) (S : Finset (Fin n))
    (z : BitString n) :=
  (D.rest k X Y \ V).filter fun g =>
    D.Clear Y g ∧ D.Facile P S z (remnant D U V S) g

lemma tax {R : Finset (Fin n)} (hg : g ∈ D.rest k X Y \ V)
    (hc : D.Clear Y g) (he : g ∈ D.paid P Y R c)
    (hr : R ⊆ S) (hz : ∀ i ∈ R, z i = c) : g ∈ taxes D P k X Y U V S z := by
  refine mem_filter.mpr ⟨hg,hc,(mem_filter.mp he).2.2.facile hr hz ?_ (D.mass_live hc.mass)⟩
  intro q hq h
  rcases mem_union.mp (a.ends hq h) with e|e
  · exact (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (a.direct e)
  exact (mem_sdiff.mp hg).2 e

theorem floor (hs : S ⊆ D.doubles k X Y) (hc : S.card ≤ 4)
    (hf : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i))
    (hz : ∀ g ∈ F, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p) :
    (taxes D P k X Y U V S z).card + 5 < 2*S.card := by
  let L := taxes D P k X Y U V S z
  let M := D.marks S
  let W := remnant D U V S
  have hsub : F ⊆ M := by
    intro g hg
    obtain ⟨i,hi,_,h⟩ := hz _ hg
    exact mem_biUnion.mpr ⟨_,hi,h.left⟩
  have he : S.Nonempty := by
    obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) a.min)
    obtain ⟨i,hi,_⟩ := hz _ hg
    exact ⟨_,hi⟩
  have h₁ : Disjoint M L := disjoint_right.mpr fun _ hl hm =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hl).1).1).2 (marked_front hs hm)
  have h₂ : Disjoint (M ∪ L) W := by
    apply disjoint_union_left.mpr
    constructor
    · exact disjoint_left.mpr fun _ hm hw => (mem_sdiff.mp
        ((mem_union.mp hw).resolve_left (fun h => a.below_clear h (marked_front hs hm)))).2 hm
    apply disjoint_left.mpr
    intro g hg hw
    have h := mem_sdiff.mp (mem_filter.mp hg).1
    exact (mem_sdiff.mp h.1).2 (a.upper (mem_sdiff.mp ((mem_union.mp hw).resolve_left h.2)).1)
  have hp : ∀ g ∈ M ∪ L, (g ∈ D.mass ∧ g ∉ Y) ∧ D.Facile P S z W g := by
    intro g hg
    rcases mem_union.mp hg with h|h
    · have hm := marked_front hs h
      have hu := (safe_front hm).clear
      refine ⟨⟨hu.mass,hu.free⟩,?_⟩
      by_cases he : g ∈ F
      · obtain ⟨i,hi,w,hw⟩ := hz g he
        have hfx := hw.force a.toRules (D.raw P (z i) (mem_singleton_self i))
        exact hfx.facile (by decide) (singleton_subset_iff.mpr hi)
          (fun _ h => by rw [mem_singleton.mp h])
      obtain ⟨i,hi,hr⟩ := mem_biUnion.mp h
      have hl := a.toRules.direct hu hr (mem_singleton_self i) (z i)
      exact (mem_filter.mp hl).2.2.facile (singleton_subset_iff.mpr hi)
        (fun _ h => by rw [mem_singleton.mp h])
        (fun _ h e => a.below_clear ((mem_union.mp (a.ends h e)).resolve_left he) hm)
        (D.mass_live hu.mass)
    obtain ⟨hu,hv⟩ := (mem_filter.mp h).2
    exact ⟨⟨hu.mass,hu.free⟩,hv⟩
  have hv := (a.reserve.restrict (show P ≤ 8*P by omega)).priced
    (fun _ h => active_selected (mem_sdiff.mp (hs h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (hs h)).1) hc
    hp (fun _ h => a.free h) h₂ (a.layers (hsub.trans subset_union_left)) he
  rw [card_union_of_disjoint h₁] at hv
  have ht : 2*S.card ≤ M.card := independent.count a.toRegular.independent hs
  have hu : 5 ≤ W.card := a.remains hs hf
  change L.card + 5 < 2*S.card
  omega

end Quad

end QGCT.Quantum.Residual.Frame
