module

public import QGCT.Transfer.Prices
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Extending and combining Boolean programs

An existing program can be replayed on top of arbitrary available
sources. Thus one can compute a whole family in a common program with
budget at most the sum of the individual gate counts.
-/

@[expose] public section

noncomputable section

namespace QGCT.Voting

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n g : ℕ} {S T : Pool n}

/-- Replay a shared program after arbitrary previous computations. -/
theorem replay (S : Pool n) (p : Program signature n g) :
    Synthesis interpretation S (available interpretation p) g := by
  induction p with
  | empty =>
    intro k q _
    refine ⟨k, q, le_rfl, Set.Subset.rfl, ?_⟩
    rintro f ⟨w, rfl⟩
    cases w with
    | input i => exact inputs_subset_available q ⟨i, rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate g p line ih =>
    let v := fun i => p.wireFunction interpretation (line.wires i)
    have h := Synthesis.gate (I := interpretation) (s := S ∪ available interpretation p)
      line.op v (fun i => Or.inr ⟨line.wires i, rfl⟩)
    apply (ih.comp h).mono Set.Subset.rfl _ le_rfl
    rintro f ⟨w, rfl⟩
    cases w with
    | input i => exact Or.inl ⟨.input i, rfl⟩
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        right
        rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
        rfl
      | cast j =>
        exact Or.inl ⟨.gate j, by rw [Program.wireFunction_gate, Program.wireFunction_gate,
          Program.gateFunction_gate_castSucc]⟩

theorem pool_synthesis (S T : Pool n) : Synthesis interpretation S T (poolCost T) := by
  obtain ⟨p, hp⟩ := poolCost_spec T
  exact (replay S p).mono Set.Subset.rfl hp le_rfl

theorem synthesis_cost (h : Synthesis interpretation S T g) :
    poolCost (T ∪ S) ≤ poolCost S + g := by
  obtain ⟨p, hp⟩ := poolCost_spec S
  obtain ⟨_, q, hq, hk, hu⟩ := h _ p hp
  exact (poolCost_le q (Set.union_subset hu (hp.trans hk))).trans hq

theorem union_cost (S T : Pool n) : poolCost (S ∪ T) ≤ poolCost S + poolCost T := by
  rw [Set.union_comm]
  exact synthesis_cost (pool_synthesis S T)

theorem iUnion_cost {ι : Type*} [Fintype ι] (T : ι → Pool n) :
    poolCost (⋃ i, T i) ≤ ∑ i, poolCost (T i) := by
  have h := Synthesis.iUnion T (fun i => poolCost (T i))
    (fun i => pool_synthesis (inputs n) (T i))
  obtain ⟨_, q, hq, _, hu⟩ := h 0 .empty (inputs_subset_available _)
  exact (poolCost_le q hu).trans (by simpa using hq)

theorem range_cost {ι : Type*} [Fintype ι] (v : ι → BooleanFunction n) :
    poolCost (Set.range v) ≤ ∑ i, complexity interpretation (single (v i)) := by
  have he (f : BooleanFunction n) : poolCost {f} = complexity interpretation (single f) :=
    optimalPrice_singleton f
  simpa only [he, Set.iUnion_singleton_eq_range] using iUnion_cost (fun i => {v i})

theorem image_cost {ι : Type*} [Fintype ι] (v : ι → BooleanFunction n) :
    poolCost (↑(univ.image v) : Pool n) ≤ ∑ i, complexity interpretation (single (v i)) := by
  simpa using range_cost v

end QGCT.Voting
