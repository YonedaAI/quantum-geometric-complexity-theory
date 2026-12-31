module

public import QGCT.Quantum.MixedRegions
public import QGCT.Quantum.AssignedColoring

/-!
# Paying for vertices with three conflicts

A third conflict is possible only if the pivot consumes another
assigned pivot. If both variables have several raw readers, the
consumed pivot is outside all one-exit regions. This raises the price
of the consuming gate. Each single-reader variable accounts for at
most three exceptions, itself and its two non-pivot gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples.Layout

variable {n t l : ℕ} {C : Circuit signature n 1} {A E U D : Finset (Fin n)} (L : Layout C A)

def crowded := univ.filter fun i => 2 < (L.neighbors i).card

theorem crowded_source {i : ↥A} (hi : i ∈ L.crowded) :
    ∃ j : ↥A, (L.pick i).gate ∈ (L.pick j).set.erase (L.pick j).gate ∧
      Wire.gate (L.pick j).gate ∈ args C (L.pick i).gate := by
  let T := L.pick i
  have hlt : (T.conflicts.erase i.val).card < ((L.neighbors i).image Subtype.val).card := by
    have hm : i.val ∈ T.conflicts := mem_insert_self _ _
    rw [card_erase_of_mem hm,card_image_of_injective _ Subtype.val_injective]
    have := T.conflicts_card
    have h := (mem_filter.mp hi).2
    omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hne,hn⟩ := L.mem_neighbors.mp hj
  obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp hn
  have hji : j.val ≠ i.val := fun he => hne (Subtype.ext he)
  have hout : j.val ∉ T.conflicts := fun hc => hx' (mem_erase.mpr ⟨hji,hc⟩)
  have heq : g = T.gate := by
    by_contra he
    exact hout (mem_insert_of_mem (mem_biUnion.mpr
      ⟨g,mem_erase.mpr ⟨he,hg⟩,Assigned.mem_rivals.mpr ⟨hji,(L.pick j).owned hg'⟩⟩))
  subst g
  have hne' : T.gate ≠ (L.pick j).gate := fun he => hji (T.unique (L.pick j) he).symm
  refine ⟨j,mem_erase.mpr ⟨hne',hg'⟩,?_⟩
  rcases (L.pick j).role _ hg' with hj | hj
  · obtain ⟨_,q,hq,hneq,hjoint⟩ := T.partner j.val hj (Ne.symm hji)
    exact (hout (mem_insert_of_mem (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨hneq,hq⟩,
      Assigned.mem_rivals.mpr ⟨hji,_,(mem_joint.mp hjoint).2,Or.inl rfl⟩⟩))).elim
  exact hj

lemma crowded_count (ha : ∀ i : ↥A, i.val ∈ D ∨ i.val ∈ U \ E)
    (R : Regions C U) (hr : R.Mixed E D) (hd : Disjoint D U)
    (hm : ∀ i ∈ D, 2 ≤ (readers C (.input i)).card) (t l : ℕ) :
    ∃ H ⊆ D, L.crowded.card ≤ H.card + 3*(U \ E).card ∧
      ∀ i ∈ H, 3*l ≤ (R.budget t hd).cost l (.input i) := by
  let H := D.filter fun i => 3*l ≤ (R.budget t hd).cost l (.input i)
  let F := univ.filter fun i : ↥A => i.val ∈ U \ E
  let G := F.biUnion fun i => (L.pick i).set.erase (L.pick i).gate
  let B := univ.filter fun i => (L.pick i).gate ∈ G
  let W := univ.filter fun i : ↥A => i.val ∈ H
  have hF : F.card ≤ (U \ E).card := card_le_card_of_injOn Subtype.val
    (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn
  have hG : G.card ≤ F.card * 2 := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    rw [card_erase_of_mem (L.pick i).main,(L.pick i).triple.1]
  have hB : B.card ≤ G.card := card_le_card_of_injOn (fun i => (L.pick i).gate)
    (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Subtype.ext (Assigned.unique _ _ h))
  have hW : W.card ≤ H.card := card_le_card_of_injOn Subtype.val
    (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn
  have hsub : L.crowded ⊆ W ∪ F ∪ B := by
    intro i hi
    obtain ⟨j,hj,hw⟩ := L.crowded_source hi
    rcases ha i with hD | hF'
    swap
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hF'⟩))
    rcases ha j with hjD | hjF
    swap
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hjF⟩,hj⟩⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨hD,?_⟩⟩))
    apply R.extra_cost hd (hm _ hD) (hr.fresh hD t)
      (mem_filter.mpr ⟨mem_univ _,(L.pick i).direct⟩) hw _ l
    intro h
    rcases mem_union.mp h with h | h
    · simp at h
    obtain ⟨g,hg,he⟩ := mem_image.mp h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hg
    exact hr.2 _ hjD p _ (mem_insert_self _ _) (Wire.gate.inj he ▸ (L.pick j).direct)
  refine ⟨H,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le W F
  omega

end QGCT.Quantum.Triples.Layout
