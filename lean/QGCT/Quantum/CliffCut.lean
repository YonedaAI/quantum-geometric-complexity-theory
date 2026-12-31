module

public import QGCT.Quantum.CliffPorts

/-!
# Deleting a closed subset behind distinct boundary labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {z : BitString n} {g h q : Fin C.size} {p w : Wire n C.size}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {f : Form (Wire n C.size)}
    {U V L M : Finset (Fin C.size)} {B : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

open Fringe (taxes)

omit a in
def exclusive (D : Frame C A π) (T : Finset (Fin n)) (W B : Finset (Fin C.size)) :=
  ∀ i ∈ T, ∀ g ∈ W, g ∈ D.readers (.input i) → ∀ q ∈ B, q ∉ D.readers (.input i)

lemma loss (hw : W ⊆ U ∪ V) (hs : S ⊆ D.doubles k X Y) (hB : B ⊆ F)
    (hf : ∀ i ∈ S, ∃ g ∈ B, g ∈ D.readers (.input i)) :
    (D.marks S ∩ W).card ≤ 1 ∧ (exclusive D T W B → (D.marks S ∩ W).card = 0) := by
  have hit (g) (hg : g ∈ D.marks S ∩ W) :
      g ∈ U ∧ ∃ i ∈ T, i ∈ affected D k X Y T V ∧ g ∈ D.readers (.input i) ∧
        ∃ q ∈ B, q ∈ D.readers (.input i) := by
    obtain ⟨hg,hw'⟩ := mem_inter.mp hg
    have hu := (mem_union.mp (hw hw')).resolve_right fun h => a.below_clear h (marked_front hs hg)
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
    obtain ⟨q,hq,he⟩ := hf _ hi
    have ht : i ∈ T := a.labels.symm ▸ origin (hs hi) hu hr
    exact ⟨hu,i,ht,a.affected_return ht (hB hq) he,hr,_,hq,he⟩
  constructor
  · apply card_le_one.mpr
    intro g hg h hh
    obtain ⟨hg,i,hi,he,hg',_⟩ := hit _ hg
    obtain ⟨hh,j,_,hf,hh',_⟩ := hit _ hh
    have eq := card_le_one.mp a.at_most_one _ he _ hf
    exact a.unique_leaf _ (a.targets hi) _ hg _ hh hg' (eq ▸ hh')
  intro hex
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨_,i,hi,_,hr,q,hq,he⟩ := hit _ hg
  exact hex _ hi _ (mem_inter.mp hg).2 hr _ hq he

/-- Count only W as discarded, even though the successor savings are
kept clear of the whole chamber. -/
lemma cut (hw : W ⊆ U ∪ V) (hc : ∀ g ∈ W, D.exits g ⊆ B ∪ W)
    (hB : B ⊆ F) (hs : S ⊆ D.doubles k X Y) (h₀ : S.Nonempty) (h₁ : S.card ≤ 6)
    (hz : ∀ g ∈ B, ∃ i ∈ S, ∃ p, D.Pair g (z i) (.input i) p) :
    W.card + (taxes D P k X Y U V S z).card < 2*S.card + (D.marks S ∩ W).card := by
  let L := taxes D P k X Y U V S z
  let M := D.marks S \ W
  have hsub : B ⊆ M := by
    intro g hg
    obtain ⟨i,hi,_,h⟩ := hz _ hg
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hi,h.left⟩,fun e =>
      a.below_clear ((mem_union.mp (hw e)).resolve_left (a.outside_inputs (hB hg))) (a.fresh (hB hg))⟩
  have ht : Disjoint M L := disjoint_right.mpr fun _ hl hm =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hl).1).1).2 (marked_front hs (mem_sdiff.mp hm).1)
  have hm : Disjoint M W := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hd : Disjoint (M ∪ L) W := by
    apply disjoint_union_left.mpr
    refine ⟨hm,disjoint_left.mpr ?_⟩
    intro g hg hg'
    have h := mem_sdiff.mp (mem_filter.mp hg).1
    exact (mem_sdiff.mp h.1).2 (a.direct ((mem_union.mp (hw hg')).resolve_right h.2))
  have hp : ∀ g ∈ M ∪ L, (g ∈ D.mass ∧ g ∉ Y) ∧ D.Facile P S z W g := by
    intro g hg
    rcases mem_union.mp hg with h|h
    · have hu := (safe_front (marked_front hs (mem_sdiff.mp h).1)).clear
      refine ⟨⟨hu.mass,hu.free⟩,?_⟩
      by_cases he : g ∈ B
      · obtain ⟨i,hi,w,hw⟩ := hz g he
        have hfx := hw.force a.toRules (D.raw P (z i) (mem_singleton_self i))
        exact hfx.facile (by decide) (singleton_subset_iff.mpr hi)
          (fun _ h => by rw [mem_singleton.mp h])
      obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
      have hl := a.toRules.direct hu hr (mem_singleton_self i) (z i)
      refine (mem_filter.mp hl).2.2.facile (singleton_subset_iff.mpr hi)
        (fun _ h => by rw [mem_singleton.mp h]) ?_ (D.mass_live hu.mass)
      intro q hq he'
      exact disjoint_left.mp hm h ((mem_union.mp (hc _ hq he')).resolve_left he)
    obtain ⟨hu,f,hf,hl,hd,hv⟩ := (mem_filter.mp h).2
    exact ⟨⟨hu.mass,hu.free⟩,f,hf,hl,fun _ h => hd _ (hw h),hv⟩
  have hL : D.Layers 9 (M ∪ L) W := a.layers hw fun g hg =>
    (hc _ hg).trans (union_subset_union (hsub.trans subset_union_left) le_rfl)
  have hv := (a.wide.restrict (show P ≤ 8*P by omega)).priced_large
    (fun _ h => active_selected (mem_sdiff.mp (hs h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (hs h)).1) h₁
    hp (fun _ h => a.internal_clear (hw h)) hd hL h₀
  rw [card_union_of_disjoint ht] at hv
  have h₂ := independent.count a.toRegular.independent hs
  have h₃ : M.card + (D.marks S ∩ W).card = (D.marks S).card := card_sdiff_add_card_inter _ _
  change W.card + L.card < _
  omega

end Six

end QGCT.Quantum.Residual.Frame
