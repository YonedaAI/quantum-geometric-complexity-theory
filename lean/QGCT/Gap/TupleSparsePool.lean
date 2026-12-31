module

public import QGCT.Gap.TupleSparseSize

/-!
# The reduction depends on the paid columns alone

Remove input projections from any old pool. This leaves
ordinary cost and every exchange cost unchanged. Any bound
on the number of true entries per row remains applicable.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Slices.Lift (batch_mono)

def Thin (S : Pool n) (t : ℕ) :=
  ∀ x, {f ∈ S | f x = true}.ncard ≤ t

structure ListOf (S : Pool n) (v : Fin k → BooleanFunction n) : Prop where
  paid : Distinct v
  subset : Set.range v ⊆ S
  full : S ⊆ inputs n ∪ Set.range v

theorem enumerate (S : Pool n) : ∃ k, ∃ v : Fin k → BooleanFunction n, ListOf S v := by
  let T := S \ inputs n
  let e := (Fintype.equivFin T).symm
  let v := fun i => (e i).val
  have he : Set.range v = T := by
    ext f
    refine ⟨?_,fun hf => ⟨e.symm ⟨f,hf⟩,by simp [v]⟩⟩
    rintro ⟨i,rfl⟩
    exact (e i).property
  refine ⟨_,v,⟨fun i j h => e.injective (Subtype.ext h),fun i => (e i).property.2⟩,
    he.subset.trans Set.sdiff_subset,?_⟩
  rw [he]
  intro f hf
  by_cases h : f ∈ inputs n
  · exact Or.inl h
  exact Or.inr ⟨hf,h⟩

theorem ListOf.batch (h : ListOf S v) (N : ℕ) :
    batchCost (Set.range v) N = batchCost S N :=
  le_antisymm (batch_mono h.subset N) (batch_relative h.full N)

theorem ListOf.cost (h : ListOf S v) :
    poolCost (Set.range v) = poolCost S := by simpa only [batchCost_one] using h.batch 1

theorem ListOf.factor (h : ListOf S v) {z : ℕ} (hh : HasFactor (Set.range v) z) :
    HasFactor S z := by
  rw [hasFactor_iff_runs]
  intro N c hc
  have hu := hh.bound N
  rw [h.batch,h.cost] at hu
  exact hu.trans (Nat.mul_le_mul_left _ (batchCost_le hc))

theorem ListOf.weight (h : ListOf S v) (ht : Thin S t) : Weight v (min t k) := by
  intro x
  apply le_min
  · let A := row v x
    have he : v '' (A : Set (Fin k)) ⊆ {f ∈ S | f x = true} := by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨h.subset (Set.mem_range_self _),active.mp hi⟩
    have hh := (Set.ncard_mono he).trans (ht x)
    rwa [Set.ncard_image_of_injective _ h.paid.1,Set.ncard_coe_finset] at hh
  simpa using card_le_univ (row v x)

theorem ListOf.free (h : ListOf S v) (hk : k = 0) (z : ℕ) : HasFactor S z := by
  rw [hasFactor_iff_runs]
  intro N c hc
  have hz : Set.range v ⊆ inputs n := by
    rintro _ ⟨i,rfl⟩
    have := i.isLt
    omega
  have he := batch_inputs hz 1
  rw [batchCost_one,h.cost] at he
  rw [he,mul_zero]
  exact Nat.zero_le _

end Sparse

end QGCT.Gap.Tuple