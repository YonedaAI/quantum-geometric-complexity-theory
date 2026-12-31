module

public import QGCT.Gap.TupleIndicatorPool

/-!
# The cost and arity of the scalar extension

Only nonconstant old outputs are counted in the accounting.
If input projections themselves are requested, they too are
retained as sections of the constructed scalar truth table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


theorem cell_count (S : Pool n) : cells S ≤ poolCost S + n := by
  have hs : varying S ⊆ S := fun _ h => h.1
  have hh := Set.ncard_mono hs
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card',Set.toFinset_card] at hh
  have hl := Slices.Lift.outputs_paid S 1
  rw [batchCost_one,mul_one,mul_one] at hl
  exact hh.trans hl

theorem clean_count (h : Disjoint S (inputs n)) : cells S ≤ poolCost S := by
  have he : (varying S).toFinset ⊆ Balance.paid S := by
    intro f hf
    have hs := (Set.mem_toFinset.mp hf).1
    exact (Balance.mem_paid _ _).mpr ⟨hs,Set.disjoint_left.mp h hs⟩
  have hu := card_le_card he
  rw [Set.toFinset_card] at hu
  have hp := price_le_batch (Slices.Lift.countPrice n) Nat.one_pos S 1
  rw [batchCost_one,one_mul,mul_one] at hp
  exact hu.trans hp

theorem bounds (S : Pool n) :
    width S ≤ n + 1 + 21*poolCost S + 22*cells S ∧
    poolCost S + 2*cells S ≤ gates (result S) ∧
    gates (result S) ≤ 33*poolCost S + 34*cells S := by
  have := bounded S
  rw [cost]
  unfold width
  omega

theorem general (S : Pool n) :
    width S ≤ 23*n + 1 + 43*poolCost S ∧
    poolCost S ≤ gates (result S) ∧ gates (result S) ≤ 67*poolCost S + 34*n := by
  have := bounds S
  have := cell_count S
  omega

theorem clean (h : Disjoint S (inputs n)) :
    width S ≤ n + 1 + 43*poolCost S ∧
    poolCost S ≤ gates (result S) ∧ gates (result S) ≤ 67*poolCost S := by
  have := bounds S
  have := clean_count h
  omega

end Indicator

end QGCT.Gap.Tuple
