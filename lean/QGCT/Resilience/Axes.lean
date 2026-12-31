module

public import QGCT.Resilience.Balance

/-!
# Two complementary coordinate subspaces force full support
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

open Langlands.Arithmetic
variable [Fintype J] [DecidableEq J]

def axes (X : Finset J) := X.powerset ∪ Xᶜ.powerset
def coordinate (X : Finset J) (j : J) (i : ↥(axes X)) := subsetBits i.val j

theorem coordinate_distinct (X : Finset J) : DistinctOn (coordinate X) univ := by
  intro i j h
  exact Subtype.ext (subsetBits.injective (funext fun u => h u (mem_univ _)))

theorem axes_card (X : Finset J) : (axes X).card + 1 =
    2^X.card + 2^(Fintype.card J-X.card) := by
  have he : X.powerset ∩ Xᶜ.powerset = {∅} := by
    ext T
    rw [mem_inter,mem_powerset,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨h,h'⟩
      apply eq_empty_iff_forall_notMem.mpr
      exact fun a ha => (mem_compl.mp (h' ha)) (h ha)
    rintro rfl
    exact ⟨empty_subset _,empty_subset _⟩
  simpa only [axes,he,card_singleton,card_powerset,card_compl] using
    card_union_add_card_inter X.powerset Xᶜ.powerset

theorem axes_cover (X : Finset J) : Covers (coordinate X) := by
  intro T ht
  have hdis : Disjoint (T ∩ X) (T ∩ Xᶜ) := by
    rw [Finset.disjoint_left]
    exact fun _ hi hj => (mem_compl.mp (mem_inter.mp hj).2) (mem_inter.mp hi).2
  have union : T ∩ X ∪ T ∩ Xᶜ = T := by
    rw [←inter_union_distrib_left]
    simp
  let i : ↥(axes X) := ⟨T ∩ X,mem_union_left _ (mem_powerset.mpr inter_subset_right)⟩
  let j : ↥(axes X) := ⟨T ∩ Xᶜ,mem_union_right _ (mem_powerset.mpr inter_subset_right)⟩
  refine ⟨i,j,?_,?_⟩
  · intro he
    have hij : T ∩ X = T ∩ Xᶜ := congrArg Subtype.val he
    rw [hij,union_self] at union
    have hh := disjoint_iff_inter_eq_empty.mp hdis
    rw [hij,inter_self] at hh
    exact ht (union.symm.trans hh)
  intro S
  change walsh (subsetBits (T ∩ X)) S * walsh (subsetBits (T ∩ Xᶜ)) S =
    walsh (subsetBits T) S
  rw [walsh_subsetBits _ S,walsh_subsetBits (T ∩ Xᶜ) S,walsh_subsetBits T S]
  rw [walsh,walsh,←prod_union hdis,union]
  rfl
end QGCT.Resilience
