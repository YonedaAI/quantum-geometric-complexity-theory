module

public import QGCT.Quantum.GuardReach

/-!
# Occupancy and branching in the retained subgraph

Every retained nonanchor has a retained ordinary successor.
Every fork contributes at least one further use. The ordinary
retained gates alone must supply all these argument positions.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} (Z : R.Anchor)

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

end QGCT.Quantum.Guard.Chart.Masks.Anchor
