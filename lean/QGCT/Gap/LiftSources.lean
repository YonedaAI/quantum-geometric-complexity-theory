module

public import QGCT.Gap.LiftEssential

/-!
# Small substitutions and their cost at every batch size

Gather reused constants and projections for free after the first
copy of each constant. The estimates also apply when the substitution
sends many arguments to one wire.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {n m g : ℕ} {S T : Pool n}

theorem cost_mono (h : S ⊆ T) : poolCost S ≤ poolCost T := (optimalPrice n).mono h

theorem cost_free (n : ℕ) : poolCost (inputs n) = 0 := (optimalPrice n).free

theorem cost_single (f : BooleanFunction n) :
    poolCost {f} = complexity interpretation (single f) := optimalPrice_singleton f

theorem cost_from_inputs (h : Synthesis interpretation (inputs n) S g) : poolCost S ≤ g := by
  have hc := synthesis_cost h
  rw [cost_free,zero_add] at hc
  exact (cost_mono Set.subset_union_left).trans hc

theorem batch_mono (h : S ⊆ T) (N : ℕ) : batchCost S N ≤ batchCost T N := by
  obtain ⟨A,ha,hb⟩ := batchCost_spec T N
  exact batchCost_le ⟨A,ha,fun U hu => h.trans (hb U hu)⟩

theorem batch_inputs (h : S ⊆ inputs n) (N : ℕ) : batchCost S N = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (batch_mono h N).trans ((batchCost_upper _ _).trans (by rw [cost_free,mul_zero]))

theorem batch_relative (h : S ⊆ inputs n ∪ T) (N : ℕ) : batchCost S N ≤ batchCost T N := by
  apply (batch_mono h N).trans
  apply (batch_union _ _ _).trans
  rw [batch_inputs Set.Subset.rfl,zero_add]

def constants (n : ℕ) : Pool n := Set.range (fun b : Bool => fun _ => b)

theorem constants_cost (n : ℕ) : poolCost (constants n) ≤ 2 := by
  apply (range_cost _).trans
  have hc (b : Bool) : complexity interpretation (single (inputCount := n) (fun _ => b)) ≤ 1 :=
    (Synthesis.const b).complexity_le
  simpa using sum_le_sum (s := univ) (fun b _ => hc b)

theorem batch_simple (φ : BitString m → BitString n)
    (h : coordinates φ ⊆ inputs m ∪ constants m) (f : BooleanFunction n) (N : ℕ) :
    batchCost {f ∘ φ} N ≤ batchCost {f} N + 2*N := by
  apply (batch_singleton φ f N).trans
  have hu := (batch_relative h N).trans ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left N (constants_cost m)))
  omega

theorem batch_project (φ : BitString m → BitString n)
    (h : coordinates φ ⊆ inputs m) (f : BooleanFunction n) (N : ℕ) :
    batchCost {f ∘ φ} N ≤ batchCost {f} N := by
  apply (batch_singleton φ f N).trans
  rw [batch_inputs h,zero_add]


end QGCT.Gap.Slices.Lift
