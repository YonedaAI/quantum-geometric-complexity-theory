module

public import QGCT.Resilience.Sparse

/-!
# A separating set on r labels needs at most r minus one original coordinates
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

variable {F : J → I → Bool} {U : Finset J}

omit [Fintype I] in
theorem restrict_to (hu : DistinctOn F U) (K : Finset I) :
    ∃ R ⊆ U, R.card ≤ K.card - 1 ∧
      ∀ i ∈ K, ∀ j ∈ K, (∀ u ∈ R, F u i = F u j) → i = j := by
  induction K using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @insert i K hi ih =>
    obtain ⟨R,hR,hc,hh⟩ := ih
    have extension : ∃ T ⊆ U, R ⊆ T ∧ T.card ≤ K.card ∧
        ∀ j ∈ K, ¬ ∀ u ∈ T, F u i = F u j := by
      by_cases h : ∃ j ∈ K, ∀ u ∈ R, F u i = F u j
      · obtain ⟨j,hj,he⟩ := h
        have ne : i ≠ j := fun eq => hi (eq.symm ▸ hj)
        have hn : ¬ ∀ u ∈ U, F u i = F u j := fun eq => ne (hu i j eq)
        push Not at hn
        obtain ⟨u,hU,hv⟩ := hn
        have hp := card_pos.mpr (show K.Nonempty from ⟨_,hj⟩)
        refine ⟨insert u R,insert_subset hU hR,subset_insert _ _,
          (card_insert_le _ _).trans (by omega),?_⟩
        intro l hl eq
        have hlj := hh l hl j hj (fun v hv =>
          (eq v (mem_insert_of_mem hv)).symm.trans (he v hv))
        exact hv (hlj ▸ eq u (mem_insert_self _ _))
      exact ⟨R,hR,Subset.rfl,hc.trans (Nat.sub_le _ _),fun j hj eq => h ⟨j,hj,eq⟩⟩
    obtain ⟨T,hT,hRT,ht,hn⟩ := extension
    refine ⟨T,hT,by simpa [card_insert_of_notMem hi] using ht,?_⟩
    intro a ha b hb he
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact False.elim (hn b hb' he)
    · exact False.elim (hn a ha' (fun u hu => (he u hu).symm))
    exact hh a ha' b hb' fun u hu => he u (hRT hu)

/-- Across all r² experiments only r−1 distinct original operators are needed. -/
theorem design [Nonempty I] (hu : DistinctOn F U) :
    ∃ R ⊆ U, R.card < Fintype.card I ∧ ∃ H ⊆ R.powerset,
      H.powerset.card ≤ (Fintype.card I)^2 ∧ DistinctOn (fused F) H := by
  obtain ⟨R,hR,hc,he⟩ := restrict_to hu univ
  rw [card_univ] at hc
  have hd : DistinctOn F R := fun i j => he i (mem_univ _) j (mem_univ _)
  exact ⟨R,hR,lt_of_le_of_lt hc (Nat.sub_lt Fintype.card_pos Nat.one_pos),sparse hd⟩
end QGCT.Resilience
