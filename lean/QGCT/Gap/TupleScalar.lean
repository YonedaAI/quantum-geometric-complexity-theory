module

public import QGCT.Gap.TupleIndicatorExact

/-!
# One output preserving all additive simultaneous savings

Every old output appears on a fixed choice of fresh bits, with
the same orientation of the old inputs for all choices. This
places a whole arbitrary finite pool in one scalar table while
preserving the difference between ordinary and batch costs.
The construction adds independent predicates, so the price
itself need not stay within a constant factor in this theorem.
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


def joinPool (T : Pool n) : BooleanFunction n :=
  fun x => decide (∃ g ∈ T, g x = true)

theorem join_test (hs : T ⊆ S) (hv : ¬ Static (joinPool T)) : Test S (joinPool T) := by
  let w : BitString (cells S+1) := Fin.cons false (fun i => decide (column S i ∈ T))
  refine ⟨hv,w,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [union_eq]
  simp [joinPool,w]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,hi,hx⟩
  rintro ⟨g,hg,hx⟩
  have hn : ¬ Static g := by
    rintro ⟨b,rfl⟩
    apply hv
    refine ⟨true,funext fun y => ?_⟩
    exact decide_eq_true ⟨_,hg,hx⟩
  obtain ⟨i,rfl⟩ := column_exists (S:=S) (f:=g) ⟨hs hg,hn⟩
  exact ⟨i,hg,hx⟩

structure Realizes (S : Pool n) (g : BooleanFunction m) : Prop where
  cofaces : ∃ e, SectionsAt S g e
  ordinary : poolCost S ≤ gates g
  discrepancy : (poolCost S:ℝ) - maximumPrice S ≤ gates g - maximumPrice {g}
  savings (N : ℕ) : batchCost {g} N + N*poolCost S ≤ N*gates g + batchCost S N

theorem realizes (S : Pool n) : Realizes S (result S) := by
  refine ⟨sections S,(general S).2.1,?_,fun N => ?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans (gap S)
  exact (Nat.le_add_right _ _).trans (saves S N)

theorem arbitrary (S : Pool n) :
    ∃ m ≤ 23*n+1+43*poolCost S, ∃ g : BooleanFunction m,
      Realizes S g ∧ gates g ≤ 67*poolCost S + 34*n :=
  ⟨_,(general S).1,_,realizes S,(general S).2.2⟩

theorem paid_only (hs : Disjoint S (inputs n)) :
    ∃ m ≤ n+1+43*poolCost S, ∃ g : BooleanFunction m,
      Realizes S g ∧ gates g ≤ 67*poolCost S :=
  ⟨_,(clean hs).1,_,realizes S,(clean hs).2.2⟩

theorem unaugmented (hs : T ⊆ S) (hv : ¬ Static (joinPool T))
    (ht : poolCost S + cells S ≤ gates (joinPool T) + extra S (joinPool T) + 1) :
    Realizes S (read S) ∧ gates (read S) = poolCost S + 2*cells S := by
  obtain ⟨_,he,hp,hb⟩ := (join_test hs hv).exact ht
  exact ⟨⟨raw_sections S,he.ge.trans' (Nat.le_add_right _ _),hp,hb⟩,he⟩

theorem obstruction (h : ¬ Realizes S (read S)) (hs : T ⊆ S) (hv : ¬ Static (joinPool T)) :
    gates (joinPool T) + extra S (joinPool T) + 2 ≤ poolCost S + cells S := by
  have : ¬poolCost S + cells S ≤ gates (joinPool T) + extra S (joinPool T) + 1 :=
    fun ht => h (unaugmented hs hv ht).1
  omega

end Indicator

end QGCT.Gap.Tuple
