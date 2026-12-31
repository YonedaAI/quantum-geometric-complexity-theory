module

public import QGCT.Quantum.ResidualMasks

/-!
# Counting the users of retained paths

We use the anchor and volume argument of Guard on the exposed
reader graph. Keep the number of expensive anchors explicit so
the bound can accommodate any prior number of exposed sources.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame.Masks

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} (R : D.Masks k)

open Classical

def marked := univ.image R.marker

lemma marker_mem (i : ↥(D.labels k)) : R.marker i ∈ R.marked :=
  mem_image_of_mem _ (mem_univ _)

lemma marker_live (i : ↥(D.labels k)) : R.marker i ∈ D.live := (mem_filter.mp (R.reader i)).1

lemma marked_card : R.marked.card = (D.labels k).card := by
  rw [marked,card_image_of_injective _ R.unique]
  simp

def step (g h : Fin C.size) : Prop :=
  h ∈ D.readers (.gate g) ∧ h ∉ R.marked

abbrev path := Relation.ReflTransGen R.step

def reach (g : Fin C.size) := univ.filter fun h => R.path g h

def keep (A : Finset (Fin C.size)) := univ.filter fun g => ∃ h ∈ A, R.path g h

variable {g h t : Fin C.size}

lemma step_info (hs : R.step g h) : g ∈ D.live ∧ g < h ∧ h ∈ D.live := by
  obtain ⟨ht,hw⟩ := mem_filter.mp hs.1
  have he := D.prior _ _ hw
  exact ⟨he.1,he.2,ht⟩

lemma path_live (hg : g ∈ D.live) (hp : R.path g h) : h ∈ D.live := by
  induction hp with
  | refl => exact hg
  | tail _ hs _ => exact (R.step_info hs).2.2

lemma keep_earlier {Z : Finset (Fin C.size)} (hh : h ∈ R.keep Z)
    (hp : R.path g h) : g ∈ R.keep Z := by
  obtain ⟨t,ht,hr⟩ := (mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_univ _,t,ht,hp.trans hr⟩

lemma kept {Z : Finset (Fin C.size)} (hg : g ∈ Z) : g ∈ R.keep Z :=
  mem_filter.mpr ⟨mem_univ _,g,hg,.refl⟩

structure Anchor where
  points : Finset (Fin C.size)
  live : points ⊆ D.live
  output : D.out ∈ points
  heavy : D.heavy k ⊆ points
  cost : k*points.card ≤ k*(D.heavy k).card+2*C.size+k
  sparse : ∀ g ∈ D.live, g ∉ R.keep points → (R.reach g).card < k*k

theorem anchor (hk : 0 < k) : Nonempty R.Anchor := by
  obtain ⟨T,L,hc,hs⟩ := Scope.sparse_cover R.reach hk
  let Z := insert D.out (D.heavy k ∪ ((T ∪ L) ∩ D.live))
  have hl : Z ⊆ D.live := insert_subset D.keep
    (union_subset (filter_subset _ _) inter_subset_right)
  have hin : (T ∪ L) ∩ D.live ⊆ Z :=
    fun _ h => mem_insert_of_mem (mem_union_right _ h)
  refine ⟨⟨Z,hl,mem_insert_self _ _,fun _ h => mem_insert_of_mem (mem_union_left _ h),?_,?_⟩⟩
  · rw [Fintype.card_fin] at hc
    have hle : Z.card ≤ (D.heavy k).card + (T.card+L.card) + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_le_card inter_subset_left).trans (card_union_le _ _)) _)
    have hz := Nat.mul_le_mul_left k hle
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hz
    omega
  intro g hg hn
  apply hs g (fun h => hn (R.kept (hin (mem_inter.mpr ⟨mem_union_right _ h,hg⟩))))
  refine disjoint_left.mpr ?_
  intro t hr ht
  have hp := (mem_filter.mp hr).2
  have h := hin (mem_inter.mpr ⟨mem_union_left _ ht,R.path_live hg hp⟩)
  exact hn (R.keep_earlier (R.kept h) hp)

end Frame.Masks

namespace Frame.Masks.Anchor

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} (Z : R.Anchor)

variable {g h t : Fin C.size}

open Classical

def retained := R.keep Z.points

def ordinary := Z.retained \ R.marked

def nexts (g : Fin C.size) := Z.ordinary.filter fun t => Wire.gate g ∈ (D.form t).deps

def forks := (Z.retained \ Z.points).filter fun g => 2 ≤ (Z.nexts g).card

def stops := Z.points ∪ Z.forks

lemma anchor_sub : Z.points ⊆ Z.retained := fun _ h => R.kept h

lemma out_stop : D.out ∈ Z.stops := mem_union_left _ Z.output

lemma earlier (hs : R.step g h) (hh : h ∈ Z.retained) : g ∈ Z.retained :=
  R.keep_earlier hh (.single hs)

lemma retained_sub : Z.retained ⊆ D.live := by
  intro g hg
  obtain ⟨h,hh,hp⟩ := (mem_filter.mp hg).2
  rcases hp.cases_head with h | ⟨t,ht,_⟩
  · exact h.symm ▸ Z.live hh
  exact (R.step_info ht).1

lemma stop_sub : Z.stops ⊆ Z.retained :=
  union_subset Z.anchor_sub ((filter_subset _ _).trans sdiff_subset)

lemma light (hg : g ∈ D.live) (hn : g ∉ Z.points) : D.weight g ≤ k :=
  le_of_not_gt fun h => hn (Z.heavy (mem_filter.mpr ⟨hg,h⟩))

lemma mem_nexts : h ∈ Z.nexts g ↔ R.step g h ∧ h ∈ Z.retained := by
  constructor
  · intro hm
    obtain ⟨hr,he⟩ := mem_filter.mp hm
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hr
    exact ⟨⟨mem_filter.mpr ⟨Z.retained_sub ht,he⟩,hn⟩,ht⟩
  rintro ⟨⟨hm,hn⟩,hr⟩
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,hn⟩,(mem_filter.mp hm).2⟩

lemma next_exists (hg : g ∈ Z.retained \ Z.points) : (Z.nexts g).Nonempty := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hg
  obtain ⟨t,ht,hp⟩ := (mem_filter.mp hh).2
  rcases hp.cases_head with h | ⟨u,hu,h⟩
  · exact (hn (h.symm ▸ ht)).elim
  exact ⟨u,Z.mem_nexts.mpr ⟨hu,R.keep_earlier (R.kept ht) h⟩⟩

lemma next_unique (hg : g ∈ Z.retained) (hn : g ∉ Z.stops) : (Z.nexts g).card = 1 := by
  have hm : g ∈ Z.retained \ Z.points :=
    mem_sdiff.mpr ⟨hg,fun h => hn (mem_union_left _ h)⟩
  have h₁ := card_pos.mpr (Z.next_exists hm)
  have h₂ : ¬2 ≤ (Z.nexts g).card :=
    fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))
  omega

lemma next_sum : (∑ g, (Z.nexts g).card) ≤ 2*Z.ordinary.card := by
  have he : (∑ g, (Z.nexts g).card) = ∑ t ∈ Z.ordinary, (D.parents t).card := by
    simp only [nexts,parents,card_filter]
    rw [sum_comm]
  rw [he,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => D.parents_card _

lemma next_minimum :
    (Z.retained \ Z.points).card + Z.forks.card ≤ ∑ g, (Z.nexts g).card := by
  rw [card_eq_sum_ones (Z.retained \ Z.points)]
  conv_lhs => rhs; unfold forks; rw [card_filter]
  rw [← sum_add_distrib]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
  intro g hg
  have h := card_pos.mpr (Z.next_exists hg)
  split <;> omega

theorem volume (hm : R.marked ⊆ Z.retained) :
    2*(D.labels k).card + Z.forks.card ≤ D.live.card + Z.points.card := by
  have h := Z.next_minimum.trans Z.next_sum
  have ha := card_sdiff_add_card_eq_card Z.anchor_sub
  have he : Z.ordinary.card + (D.labels k).card = Z.retained.card := by
    rw [ordinary,← R.marked_card,card_sdiff_add_card_eq_card hm]
  have := card_le_card Z.retained_sub
  omega

end Frame.Masks.Anchor

end QGCT.Quantum.Residual
