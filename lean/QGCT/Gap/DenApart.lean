module

public import QGCT.Gap.BackgroundTriples

/-!
# Additivity for disjunction families sharing no pair

Input variables may occur on both sides. Every individual pair
of variables must occur on at most one side. In particular
an arbitrary shared circuit cannot save any gates by merging
the two families.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

def active (F : Family n) := F.biUnion eligible

@[simp] theorem mem_active : D ∈ active F ↔ ∃ T ∈ F, Hit T D := by simp [active]

def Apart (F G : Family n) := Disjoint (active F) (active G)

theorem hit_some (T : Triple n) : ∃ D, Hit T D := by
  obtain ⟨D,hd⟩ := common_pair (target_witnesses T)
  exact ⟨D,hd T (target_witnesses T)⟩

theorem Apart.disjoint (h : Apart F G) : Disjoint F G := by
  refine disjoint_left.mpr fun T hf hg => ?_
  obtain ⟨D,hd⟩ := hit_some T
  exact disjoint_left.mp h (mem_active.mpr ⟨T,hf,hd⟩) (mem_active.mpr ⟨T,hg,hd⟩)

theorem project (u : Pairs n) (hu : Covers F N u) :
    integerCost F N ≤ ∑ D ∈ active F, u.count D := by
  let v := pack fun D => if D ∈ active F then u.count D else 0
  have hv : Covers F N v := by
    intro T ht
    refine (hu T ht).trans_eq ?_
    unfold v
    rw [← sum_count_eligible,multiplicity_pack]
    exact sum_congr rfl fun D hd =>
      (ite_eq_left (mem_active.mpr ⟨T,ht,mem_eligible.mp hd⟩)).symm
  refine hv.integer_upper.trans_eq ?_
  unfold v
  rw [card_pack,← sum_filter,filter_mem_eq_inter,univ_inter]

variable (h : Apart F G)
include h

theorem Apart.integer (N : ℕ) :
    integerCost (F ∪ G) N = integerCost F N + integerCost G N := by
  apply le_antisymm
  · obtain ⟨u,hu,hc⟩ := integer_attained F N
    obtain ⟨v,hv,hd⟩ := integer_attained G N
    have hr : Covers (F ∪ G) N (u+v) := by
      intro T ht
      rw [multiplicity_add]
      rcases mem_union.mp ht with ht|ht
      · exact (hu T ht).trans (Nat.le_add_right _ _)
      exact (hv T ht).trans (Nat.le_add_left _ _)
    exact hr.integer_upper.trans_eq (by rw [Multiset.card_add,hc,hd])
  obtain ⟨u,hu,hc⟩ := integer_attained (F ∪ G) N
  have hf : Covers F N u := fun T ht => hu T (mem_union_left _ ht)
  have hg : Covers G N u := fun T ht => hu T (mem_union_right _ ht)
  refine (Nat.add_le_add (project u hf) (project u hg)).trans ?_
  rw [← sum_union h,← hc,← sum_count]
  exact sum_le_sum_of_subset (subset_univ _)

theorem Apart.batch (N : ℕ) :
    batchCost (outputs (F ∪ G)) N = batchCost (outputs F) N + batchCost (outputs G) N := by
  rw [integer_exact,integer_exact,integer_exact,h.integer,card_union_of_disjoint h.disjoint,
    Nat.mul_add]
  omega

theorem Apart.ordinary :
    poolCost (outputs (F ∪ G)) = poolCost (outputs F) + poolCost (outputs G) := by
  simpa only [batchCost_one] using h.batch 1

theorem Apart.maximum :
    maximumPrice (outputs (F ∪ G)) = maximumPrice (outputs F) + maximumPrice (outputs G) := by
  refine tendsto_nhds_unique (average_tendsto_price _) ?_
  simpa only [h.batch,Nat.cast_add,add_div] using
    (average_tendsto_price (outputs F)).add (average_tendsto_price (outputs G))

end QGCT.Gap.Cover.Block
