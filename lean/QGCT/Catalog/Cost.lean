module

public import QGCT.Catalog.Frontier

/-!
# Exact cost of a program's full available pool

Counting distinct functions suffices when every intermediate is requested.
A repeated function does not need another wire. This statement is specific
to whole available pools, since a partial request can require extra gates.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

theorem inputs_card (m : ℕ) : (inputs (U := Bool) m).ncard = m := by
  rw [inputs, Set.ncard_range_of_injective, Nat.card_fin]
  intro i j he
  by_contra h
  have hz := congrFun he (fun a => decide (i = a))
  simp [h] at hz

theorem available_empty (m : ℕ) :
    available interpretation (.empty : Program signature m 0) = inputs m := by
  refine Set.Subset.antisymm ?_ (inputs_subset_available _)
  rintro _ ⟨(_|j),rfl⟩
  · exact ⟨_,rfl⟩
  exact Fin.elim0 j

theorem available_gate (p : Program signature m k) (l : Line signature m k) :
    available interpretation (p.gate l) =
      insert (applyGate l.op (fun i => p.wireFunction interpretation (l.wires i)))
        (available interpretation p) := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset ?_ ?_)
  · rintro _ ⟨(i|g),rfl⟩
    · exact Set.mem_insert_of_mem _ ⟨.input i, rfl⟩
    induction g using Fin.lastCases with
    | last =>
      apply Set.mem_insert_iff.mpr
      left
      rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
      rfl
    | cast j =>
      apply Set.mem_insert_of_mem
      exact ⟨.gate j, by rw [Program.wireFunction_gate, Program.wireFunction_gate,
        Program.gateFunction_gate_castSucc]⟩
  · refine ⟨.gate (Fin.last k), ?_⟩
    rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
    rfl
  · rintro _ ⟨(i|j),rfl⟩
    · exact ⟨.input i, rfl⟩
    exact ⟨.gate j.castSucc, by rw [Program.wireFunction_gate, Program.wireFunction_gate,
        Program.gateFunction_gate_castSucc]⟩

theorem available_card_le (p : Program signature m k) :
    (available interpretation p).ncard ≤ m + k := by
  rw [available, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Fintype.card_range_le _).trans Wire.card.le

theorem pool_card_le (S : Pool m) : S.ncard ≤ m + poolCost S := by
  obtain ⟨p,hp⟩ := poolCost_spec S
  exact (Set.ncard_le_ncard hp).trans (available_card_le p)

/-- Whole available pools attain the obvious counting bound. -/
theorem available_cost (p : Program signature m k) :
    m + poolCost (available interpretation p) = (available interpretation p).ncard := by
  refine le_antisymm ?_ (pool_card_le _)
  induction p with
  | empty =>
    rw [available_empty, inputs_card]
    change m + (optimalPrice m).value _ ≤ m
    rw [(optimalPrice m).free, Nat.add_zero]
  | @gate k p l ih =>
    let S := available interpretation p
    let v := fun i => p.wireFunction interpretation (l.wires i)
    have hv : ∀ i, v i ∈ S := fun i => ⟨l.wires i, rfl⟩
    rw [available_gate]
    change m + poolCost (insert (applyGate l.op v) S) ≤ (insert (applyGate l.op v) S).ncard
    by_cases h : applyGate l.op v ∈ S
    · rw [Set.insert_eq_of_mem h]
      exact ih
    rw [Set.ncard_insert_of_notMem h]
    exact (Nat.add_le_add_left ((optimalPrice m).step S l.op v hv) m).trans
      (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right ih 1)

/-- The exact simultaneous price of every Boolean function of `m` inputs. -/
theorem universe_cost (m : ℕ) :
    m + poolCost (Set.univ : Pool m) = 2 ^ (2 ^ m) := by
  obtain ⟨p,hp⟩ := poolCost_spec (Set.univ : Pool m)
  have h := available_cost p
  rw [Set.eq_univ_of_univ_subset hp, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  simpa [BooleanFunction, BitString, Fintype.card_fun] using h

end QGCT.Catalog
