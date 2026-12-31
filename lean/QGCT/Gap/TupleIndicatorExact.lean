module

public import QGCT.Gap.TupleSections
public import QGCT.Gap.TupleIndicatorBounds
public import QGCT.Gap.TupleIndicatorSupport

/-!
# A local certificate that the unaugmented readout suffices

It is enough to find one nonconstant OR of old outputs whose
cost, including every formerly essential coordinate it ignores,
saturates the budget of the shared pool followed by OR gates.
The criterion also bounds the shortfall when saturation is approximate.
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


open Slices

def extra (S : Pool n) (f : BooleanFunction n) :=
  (domain (column S) \ Support.support f).card

structure Test (S : Pool n) (f : BooleanFunction n) : Prop where
  varies : ¬ Static f
  pinning : ∃ w, unionAt (column S) w = f

theorem Test.lower (h : Test S f) :
    Lower f (read S) (extra S f + (cells S+1)) := by
  obtain ⟨w,hw⟩ := h.pinning
  exact union_support (columns_vary S) w hw h.varies

theorem Test.lost (h : Test S f) :
    Indicator.lost S + gates f + extra S f + 1 ≤ poolCost S + cells S := by
  have hh := h.lower.cost
  have hu : gates (read S) ≤ poolCost S + 2*cells S := by
    simpa only [batchCost_one,Lift.cost_single,one_mul,gates,read] using batch (columns_in S) 1
  unfold Indicator.lost shortage
  omega

theorem Test.tight (h : Test S f) {r : ℕ}
    (ht : poolCost S + cells S ≤ gates f + extra S f + 1 + r) :
    Indicator.lost S ≤ r ∧
    width S ≤ n + cells S + 1 + 21*r ∧
    gates (result S) ≤ poolCost S + 2*cells S + 32*r := by
  have hh := h.lost
  rw [cost]
  unfold width
  omega

theorem Test.exact (h : Test S f)
    (ht : poolCost S + cells S ≤ gates f + extra S f + 1) :
    Indicator.lost S = 0 ∧ gates (read S) = poolCost S + 2*cells S ∧
    (poolCost S:ℝ) - maximumPrice S ≤ gates (read S) - maximumPrice {read S} ∧
    ∀ N, batchCost {read S} N + N*poolCost S ≤ N*gates (read S) + batchCost S N := by
  have hp : Indicator.lost S = 0 := by have := h.lost; omega
  have hu : gates (read S) ≤ poolCost S + 2*cells S := by
    simpa only [batchCost_one,Lift.cost_single,one_mul,gates,read] using batch (columns_in S) 1
  have he : gates (read S) = poolCost S + 2*cells S := by have := h.lower.cost; omega
  refine ⟨hp,he,?_,fun N => ?_⟩
  · have hh : maximumPrice {read S} ≤ maximumPrice S + (2*cells S:ℕ) := price (columns_in S)
    rw [he]
    push_cast at hh ⊢
    linarith only [hh]
  have hh : batchCost {read S} N ≤ batchCost S N + N*(2*cells S) := batch (columns_in S) N
  rw [he,Nat.mul_add]
  omega

theorem Test.batch_exact (h : Test S f)
    (ht : batchCost S N + N*cells S ≤ batchCost {f} N + N*extra S f + N) :
    batchCost {read S} N = batchCost S N + N*(2*cells S) := by
  refine le_antisymm ?_ ?_
  · exact batch (columns_in S) N
  linarith only [ht,h.lower.batch N]

theorem Test.price_exact (h : Test S f)
    (ht : maximumPrice S + cells S ≤ maximumPrice {f} + extra S f + 1) :
    maximumPrice {read S} = maximumPrice S + (2*cells S:ℕ) := by
  refine le_antisymm ?_ ?_
  · exact price (columns_in S)
  have hh := h.lower.price
  push_cast at hh ⊢
  linarith only [ht,hh]

end Indicator

end QGCT.Gap.Tuple
