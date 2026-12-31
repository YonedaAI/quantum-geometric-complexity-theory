module

public import QGCT.Gap.GuardDisjoint

/-!
# Linear gap amplification for any old pool

Both finite batch savings and the gap to the largest
normalized submodular price survive the direct sum.
The ordinary lower bound holds even against completions
meeting only the prescribed tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}


theorem free_tail (r : ℕ) :
    Voting.coordinates (Fin.tail : BitString (r+1) → BitString r) ⊆ inputs (r+1) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,rfl⟩

theorem maximum_relative {S V : Pool r} (hs : S ⊆ inputs r ∪ V) :
    maximumPrice S ≤ maximumPrice V := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained S
  rw [← hp]
  apply le_trans _ (price_le_maximum p hb V)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hu := (p.mono hs).trans (Voting.price_union p (inputs r) V)
  rw [p.free,zero_add] at hu
  exact_mod_cast hu

theorem copy_batch (U : Pool r) (N : ℕ) :
    batchCost (insert (address r) (copies U)) N ≤ batchCost U N := by
  have hu : insert (address r) (copies U) ⊆ inputs (r+1) ∪ copies U :=
    Set.insert_subset (Or.inl ⟨0,rfl⟩) Set.subset_union_right
  apply (Slices.Lift.batch_relative hu N).trans
  apply (Voting.batch_substitution Fin.tail U N).trans
  rw [Slices.Lift.batch_inputs (free_tail r),zero_add]

theorem copy_price (U : Pool r) :
    maximumPrice (insert (address r) (copies U)) ≤ maximumPrice U := by
  have hu : insert (address r) (copies U) ⊆ inputs (r+1) ∪ copies U :=
    Set.insert_subset (Or.inl ⟨0,rfl⟩) Set.subset_union_right
  apply (maximum_relative hu).trans
  apply (Voting.maximum_substitution Fin.tail U).trans
  have hp := Voting.maximum_cost (Voting.coordinates (Fin.tail : BitString (r+1) → BitString r))
  rw [← batchCost_one,Slices.Lift.batch_inputs (free_tail r),Nat.cast_zero] at hp
  exact add_le_of_nonpos_left hp

theorem disjoint_batch (U : Pool r) (m N : ℕ) :
    batchCost (disjoint U m) N + m*(N/2) ≤ batchCost U N + N*(11*m) :=
  (attach_batch (address r) (copies U) m N).trans (Nat.add_le_add_right (copy_batch U N) _)

theorem disjoint_price (U : Pool r) (m : ℕ) :
    maximumPrice (disjoint U m) ≤ maximumPrice U + (21*(m:ℝ))/2 :=
  (attach_price (address r) (copies U) m).trans (add_le_add_left (copy_price U) _)

theorem disjoint_gap (U : Pool r) (m : ℕ) :
    (poolCost U : ℝ) - maximumPrice U + m/2 ≤
      (poolCost (disjoint U m) : ℝ) - maximumPrice (disjoint U m) := by
  rw [disjoint_exact]
  push_cast
  linarith only [disjoint_price U m]

theorem Checks.savings {q : Program signature (r+1+7*m) k} (hq : Checks U m q) (N : ℕ) :
    batchCost (disjoint U m) N + N*poolCost U + m*(N/2) ≤ N*k + batchCost U N := by
  have h := Nat.mul_le_mul_left N (checks_optimal hq)
  rw [disjoint_exact,Nat.mul_add] at h
  have := disjoint_batch U m N
  omega

theorem Checks.gap {q : Program signature (r+1+7*m) k} (hq : Checks U m q) :
    (poolCost U : ℝ) - maximumPrice U + m/2 ≤ (k:ℝ) - maximumPrice (disjoint U m) :=
  (disjoint_gap U m).trans (sub_le_sub (by exact_mod_cast checks_optimal hq) le_rfl)

end QGCT.Gap.PairTests.Isolation.Guard
