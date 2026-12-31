module

public import QGCT.Secret.Universal
public import Mathlib.Data.Finset.Max

/-!
# Using only maximal unqualified coalitions

Every unqualified coalition extends to a maximal one. These
maximal sets are incomparable. After omitting a fixed
participant, those that the participant can read remain
incomparable on the remaining coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


def Block (M : Set α → Prop) (S : Set α) : Prop :=
  ¬ M S ∧ ∀ T, ¬ M T → S ⊆ T → T ⊆ S

abbrev Blocks (M : Set α → Prop) := {S : Set α // Block M S}

def blocking (M : Set α → Prop) (t : Blocks M) := t.val

variable {M : Set α → Prop}

theorem incomparable {u v : Blocks M} (h : blocking M u ⊆ blocking M v) : u = v :=
  Subtype.ext (Set.Subset.antisymm h (u.property.2 _ v.property.1 h))

theorem read_incomparable {i : α} {u v : Cover.Reads (blocking M) i}
    (h : others i u.val.val ⊆ others i v.val.val) : u = v :=
  Subtype.ext (incomparable (others_reflect u.property h))

variable [Fintype α]

theorem maximal_extension {S : Set α} (hs : ¬ M S) :
    ∃ T, Block M T ∧ S ⊆ T := by
  let I := univ.filter (fun T : Set α => ¬ M T ∧ S ⊆ T)
  have hi : S ∈ I := mem_filter.mpr ⟨mem_univ _,hs,Set.Subset.rfl⟩
  obtain ⟨T,ht,hm⟩ := I.exists_max_image (fun U => U.toFinset.card) ⟨_,hi⟩
  obtain ⟨hn,h₁⟩ := (mem_filter.mp ht).2
  refine ⟨T,⟨hn,?_⟩,h₁⟩
  intro U hu htu
  have hc := hm U (mem_filter.mpr ⟨mem_univ _,hu,h₁.trans htu⟩)
  have he := eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr htu) hc
  exact Set.toFinset_subset_toFinset.mp he.ge

theorem maximal_cover (hm : Monotone M) : Cover M (blocking M) := by
  intro S
  constructor
  · intro hs
    obtain ⟨T,ht,hu⟩ := maximal_extension hs
    exact ⟨⟨T,ht⟩,hu⟩
  exact fun ⟨t,ht⟩ hs => t.property.1 (hm ht hs)

end QGCT.Secret