module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Two witnesses for a laminar family of possible bottlenecks

Let F be a laminar family of subsets of S. If deleting any one of
them leaves at least b elements, two fixed sets of size at least b/3
suffice to certify this. For every deletion at least one of the two
fixed sets is entirely untouched.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Cone.Dominator

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {S U V : Finset α} {b : ℕ}

def Nested (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

private def Whole (F : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ A ∈ F, A ⊆ U ∨ Disjoint A U

private lemma join (hU : Whole F U) (hV : Whole F V) : Whole F (U ∪ V) := by
  intro A hA
  rcases hU A hA with ha | ha
  · exact Or.inl (ha.trans subset_union_left)
  rcases hV A hA with hb | hb
  · exact Or.inl (hb.trans subset_union_right)
  exact Or.inr (disjoint_union_right.mpr ⟨ha,hb⟩)

private lemma enlarge (hl : Nested F) {A : Finset α} (hA : A ∈ F) :
    ∃ B ∈ F, A ⊆ B ∧ Whole F B := by
  let G := F.filter fun B => A ⊆ B
  obtain ⟨B,hB,hmax⟩ := exists_max_image G Finset.card ⟨A,mem_filter.mpr ⟨hA,Subset.rfl⟩⟩
  obtain ⟨hB,hAB⟩ := mem_filter.mp hB
  refine ⟨B,hB,hAB,fun D hD => ?_⟩
  rcases hl D hD B hB with hd | hd | hd
  · exact Or.inl hd
  · have he := eq_of_subset_of_card_le hd (hmax D (mem_filter.mpr ⟨hD,hAB.trans hd⟩))
    exact Or.inl he.ge
  · exact Or.inr hd

private lemma split_witness (hU : Whole F U) (hs : U ⊆ S)
    (hb : b ≤ 3*U.card) (hc : b ≤ 3*(S \ U).card) :
    ∃ L R : Finset α, b ≤ 3*L.card ∧ b ≤ 3*R.card ∧
      ∀ A ∈ F, L ⊆ S \ A ∨ R ⊆ S \ A := by
  refine ⟨U,S \ U,hb,hc,fun A ha => ?_⟩
  rcases hU A ha with h | h
  · exact Or.inr (sdiff_subset_sdiff_right S h)
  · exact Or.inl fun _ hi => mem_sdiff.mpr ⟨hs hi,disjoint_right.mp h hi⟩

theorem witnesses (hl : Nested F) (hs : ∀ A ∈ F, A ⊆ S)
    (hb : b ≤ S.card) (hmin : ∀ A ∈ F, b ≤ (S \ A).card) :
    ∃ L R : Finset α, b ≤ 3*L.card ∧ b ≤ 3*R.card ∧
      ∀ A ∈ F, L ⊆ S \ A ∨ R ⊆ S \ A := by
  classical
  by_cases h0 : b = 0
  · exact ⟨∅,∅,by omega,by omega,fun _ _ => Or.inl (empty_subset _)⟩
  let G := S.powerset.filter fun U => Whole F U ∧ 3*U.card < b
  have he : (∅ : Finset α) ∈ G :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ _ => Or.inr (by simp),by simp; omega⟩
  obtain ⟨U,hU,hmax⟩ := exists_max_image G Finset.card ⟨∅,he⟩
  obtain ⟨hsu,hu,hsmall⟩ := mem_filter.mp hU
  replace hsu := mem_powerset.mp hsu
  by_cases hall : ∀ A ∈ F, A ⊆ U
  · have hh : b ≤ 3*(S \ U).card := by
      have := card_sdiff_add_card_eq_card hsu
      omega
    exact ⟨S \ U,S \ U,hh,hh,fun A ha => Or.inl (sdiff_subset_sdiff_right S (hall A ha))⟩
  push Not at hall
  obtain ⟨A,hA,hna⟩ := hall
  obtain ⟨B,hB,hAB,hb'⟩ := enlarge hl hA
  by_cases hbig : b ≤ 3*B.card
  · have := hmin B hB
    exact split_witness hb' (hs B hB) hbig (by omega)
  have hsub := union_subset hsu (hs B hB)
  have hwhole := join hu hb'
  have hge : b ≤ 3*(U ∪ B).card := by
    by_contra! hlt
    have hc := hmax (U ∪ B) (mem_filter.mpr ⟨mem_powerset.mpr hsub,hwhole,hlt⟩)
    have he := eq_of_subset_of_card_le subset_union_left hc
    exact hna (hAB.trans (he.symm ▸ subset_union_right))
  apply split_witness hwhole hsub hge
  have := card_sdiff_add_card_eq_card hsub
  have := card_union_le U B
  omega

end QGCT.Quantum.Cone.Dominator
