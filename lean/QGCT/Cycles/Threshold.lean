module

public import QGCT.Cycles.Weighted

/-!
# Every integer-weighted coverage threshold and every cardinality threshold
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Coverage

variable {β : Type*} [Fintype β] {t : ℕ}

/-- Repeated sets encode nonnegative integer weights. -/
def blocks (G : β → Set α) (w : β → ℕ) : List (Set α) :=
  univ.toList.flatMap fun i => List.replicate (w i) (G i)

theorem block_length (G : β → Set α) (w : β → ℕ) :
    (blocks G w).length = ∑ i, w i := by
  simp only [blocks,List.length_flatMap,List.length_replicate,Finset.sum_map_toList]

theorem block_hits (G : β → Set α) (w : β → ℕ) (S : Set α) :
    hits (blocks G w) S = ∑ i with ¬ Disjoint (G i) S, w i := by
  rw [hits,blocks,List.countP_flatMap,Finset.sum_map_toList,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,List.countP_replicate,decide_eq_true_eq]

/-- A row bound polynomial in the total weight, including when groups
share wires. No independent copy of the mark is supplied to a group. -/
theorem weighted (G : β → Set α) (w : β → ℕ) (ht : 0<t) :
    ∃ P : BinaryPool α (Rows (blocks G w) t) (Rows (blocks G w) t),
      (Fintype.card (Rows (blocks G w) t) = size (∑ i, w i) t) ∧
      ∀ (K : Type*) [Field K], IsLeast (ranks K P ∅) (price (∑ i, w i) t) ∧
        ∀ S, IsLeast (ranks K P S)
          (price (∑ i, w i) t + if t≤∑ i with ¬ Disjoint (G i) S, w i then 1 else 0) := by
  refine ⟨pool (blocks G w) t,?_,fun K _ => ⟨?_,fun S => ?_⟩⟩
  · rw [count,block_length]
  · simpa only [block_length] using empty_cost (blocks G w) K ht
  simpa only [block_length,block_hits] using minimum (blocks G w) K S t

variable [Fintype α]

abbrev singles (α : Type*) [Fintype α] := blocks (fun i : α => ({i}:Set α)) (fun _ => 1)

theorem singles_length (α : Type*) [Fintype α] : (singles α).length = Fintype.card α := by
  simp [singles,block_length]

theorem singles_hits (S : Set α) : hits (singles α) S = Fintype.card S := by
  rw [singles,block_hits,Fintype.card_subtype]
  simp [Set.disjoint_singleton_left]

/-- The exact minimum equals its empty-set value plus the threshold
indicator. Both coefficient fields and subsets are quantified after the pool. -/
theorem threshold (α : Type*) [Fintype α] (ht : 0<t) :
    ∃ P : BinaryPool α (Rows (singles α) t) (Rows (singles α) t),
      (Fintype.card (Rows (singles α) t) = size (Fintype.card α) t) ∧
      ∀ (K : Type*) [Field K], IsLeast (ranks K P ∅) (price (Fintype.card α) t) ∧
        ∀ S, IsLeast (ranks K P S)
          (price (Fintype.card α) t + if t≤Fintype.card S then 1 else 0) := by
  refine ⟨pool (singles α) t,?_,fun K _ => ⟨?_,fun S => ?_⟩⟩
  · rw [count,singles_length]
  · simpa only [singles_length] using empty_cost (singles α) K ht
  simpa only [singles_length,singles_hits] using minimum (singles α) K S t


end Coverage

end Switching

end QGCT.Cycles
