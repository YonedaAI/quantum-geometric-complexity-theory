module

public import QGCT.Gap.TupleCrossingBank

/-!
# One compare-exchange between the two prepared pools

Two ordinary preparations both contain the first labels.
Their union admits the remaining labels at one gate each,
and their intersection retains the first labels while the
remaining ones are synthesized independently.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


variable {A B X Y : Pool n}

theorem loaded (U : Pool n) (hu : inputs n ⊆ U) (Y : Pool n) :
    Run (rules n) {U} {Y ∪ U} (poolCost Y) := by
  have hh := PairTests.adjoin (w:=fun _ => 1) hu (pool_run Y)
  simpa only [Multiset.map_singleton,Set.empty_union,standard] using hh

theorem load (Y : Pool n) : Run (rules n) {∅} {Y ∪ inputs n} (poolCost Y) := by
  simpa only [zero_add] using
    (seed_run n).trans (loaded (inputs n) Set.Subset.rfl Y)

theorem complete (hx : X ⊆ A) (hy : ∀ f ∈ Y, Probe.Direct A f) :
    Run (rules n) {A} {X ∪ Y} Y.ncard := by
  have h := Probe.accumulate A Y.toFinset (fun f hf => hy f (Set.mem_toFinset.mp hf))
  rw [Set.coe_toFinset,← Set.ncard_eq_toFinset_card'] at h
  have hi : X ∪ Y ⊆ Y ∪ A := Set.union_subset
    (hx.trans Set.subset_union_right) Set.subset_union_left
  exact h.trans (discard_run hi)

theorem exchange_bound (ha : X ⊆ A) (hb : X ⊆ B) (hy : ∀ f ∈ Y, Probe.Direct (A ∪ B) f) :
    batchCost (X ∪ Y) 2 ≤ poolCost A + poolCost B + (Y.ncard + poolCost Y) := by
  let U := A ∪ inputs n
  let W := B ∪ inputs n
  have hi : inputs n ⊆ U ∩ W := Set.subset_inter Set.subset_union_right Set.subset_union_right
  have hu : A ∪ B ⊆ U ∪ W := Set.union_subset_union Set.subset_union_left Set.subset_union_left
  have hx : X ⊆ U ∩ W := Set.subset_inter (ha.trans Set.subset_union_left)
    (hb.trans Set.subset_union_left)
  have hl := complete (ha.trans (Set.subset_union_left.trans hu))
    (fun f hf => (hy f hf).enlarge hu)
  have hr := (loaded _ hi Y).trans (discard_run (show X ∪ Y ⊆ Y ∪ (U ∩ W) from
    Set.union_subset (hx.trans Set.subset_union_right) Set.subset_union_left))
  have hh := (((load A).add (load B)).trans (exchange_run U W)).trans (hl.add hr)
  simp only [add_zero] at hh
  exact batchCost_le (produces_iff.mpr (by simpa only [two_smul] using hh))

end Crossing

end Cells

end QGCT.Gap.Tuple