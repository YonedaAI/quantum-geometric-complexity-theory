module

public import QGCT.Gap.PairPositive
public import QGCT.Gap.WeightedExchange

/-!
# Adjoining common information to a batch

Once primary inputs are present, an arbitrary common
pool is carried through every move. This gives a union
inequality at each fixed batch size, including for
nonuniform operation costs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

open Slices

variable {w : Op → ℕ} {U : Pool n} {A B : Multiset (Pool n)}

theorem adjoin_move (hU : inputs n ⊆ U) (r : Move (Pool n)) (hr : r ∈ weightedRules w n) :
    Run (weightedRules w n) (r.take.map (· ∪ U)) (r.give.map (· ∪ U)) r.cost := by
  rcases (mem_weightedRules _ _).mp hr with
    rfl | ⟨S,T,he,rfl⟩ | ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
  · simp only [seed,Multiset.map_singleton,Set.empty_union,Set.union_eq_self_of_subset_left hU]
    exact .refl _
  · simp only [Batch.discard,Multiset.map_singleton]
    exact weighted_discard_run _ (Set.union_subset_union he Set.Subset.rfl)
  · have hu : S ∪ T ∪ U = (S ∪ U) ∪ (T ∪ U) := by ext; simp; tauto
    have hi : S ∩ T ∪ U = (S ∪ U) ∩ (T ∪ U) := by ext; simp; tauto
    simp only [exchange,Multiset.map_singleton,Multiset.map_add,hu,hi]
    exact weighted_exchange_run _ _ _
  simp only [weightedGate,Multiset.map_singleton,Set.insert_union]
  exact weighted_gate_run _ _ _ _ (fun i => Or.inl (hv i))

theorem adjoin (hU : inputs n ⊆ U) (h : Run (weightedRules w n) A B k) :
    Run (weightedRules w n) (A.map (· ∪ U)) (B.map (· ∪ U)) k := by
  induction h with
  | refl => exact .refl _
  | cons r hr X _ ih =>
    rw [Multiset.map_add] at ih ⊢
    exact ((adjoin_move hU r hr).right (X.map (· ∪ U))).trans ih

theorem weighted_add (w : Op → ℕ) (S T : Pool n) (N : ℕ) :
    cost (weightedRules w n) ∅ (S ∪ T) N ≤
      cost (weightedRules w n) ∅ S N + cost (weightedRules w n) ∅ T N := by
  have h := adjoin (show inputs n ⊆ inputs n from Set.Subset.rfl)
    (cost_spec (weighted_access w n) S N)
  have k := adjoin (show inputs n ⊆ S ∪ inputs n from Set.subset_union_right)
    (cost_spec (weighted_access w n) T N)
  simp only [Multiset.map_nsmul,Multiset.map_singleton,Set.empty_union] at h k
  have hu : S ∪ T ⊆ T ∪ (S ∪ inputs n) := by intro x; simp; tauto
  have hu' := ((((weighted_seed_run w n).smul N).trans h).trans k).trans
    ((weighted_discard_run w hu).smul N)
  simpa only [mul_zero,add_zero,zero_add] using cost_le hu'

theorem batch_add (S T : Pool n) (N : ℕ) :
    batchCost (S ∪ T) N ≤ batchCost S N + batchCost T N := by
  rw [batchCost_eq,batchCost_eq,batchCost_eq]
  exact weighted_add (fun _ => 1) S T N

theorem batch_join (x y : Wire n) (N : ℕ) :
    batchCost {joinBit x y} N ≤ batchCost {x} N + batchCost {y} N + N := by
  let T : Pool n := {x} ∪ {y}
  let v := fun i : Fin 2 => if i.val = 0 then x else y
  have hv (i) : v i ∈ T := by unfold v; split <;> simp [T]
  have hp : {joinBit x y} ⊆ insert (applyGate .or v) T :=
    Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have hh := (gate_run T .or v hv).trans (discard_run hp)
  have hr := (produces_iff.mp (batchCost_spec T N)).trans (hh.smul N)
  exact (batchCost_le (produces_iff.mpr hr)).trans
    (Nat.add_le_add (batch_add {x} {y} N) (by simp))

end QGCT.Gap.PairTests
