module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

/-!
# Semantic prices for circuits with shared wires

The state is the set of Boolean functions available on the wires. A single
gate may read the same function twice, and it leaves all old wires available.
A locally bounded potential is therefore sound even on unrestricted DAGs.
-/

@[expose] public section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT

variable {n : ℕ}

abbrev Pool (n : ℕ) := Set (BooleanFunction n)

/-- Apply an operation pointwise to a tuple of truth tables. -/
def applyGate (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
    BooleanFunction n := fun x => interpretation o (fun i => v i x)

/-- A price for a pool, in units of gates. -/
structure Price (n : ℕ) where
  value : Pool n → ℕ
  mono : Monotone value
  free : value (inputs n) = 0
  step (s : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ s) : value (insert (applyGate o v) s) ≤ value s + 1

namespace Price

theorem program_bound (p : Price n) {g : ℕ} (c : Program signature n g) :
    p.value (available interpretation c) ≤ g := by
  induction c with
  | empty =>
    refine (p.mono (show available interpretation .empty ⊆ inputs n from ?_)).trans p.free.le
    rintro _ ⟨w, rfl⟩
    cases w with
    | input i => exact ⟨i, rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate g c line ih =>
    let s := available interpretation c
    let v := fun i => c.wireFunction interpretation (line.wires i)
    have hv : ∀ i, v i ∈ s := fun i => ⟨line.wires i, rfl⟩
    refine le_trans (p.mono ?_) ((p.step s line.op v hv).trans (Nat.add_le_add_right ih 1))
    rintro _ ⟨w, rfl⟩
    cases w with
    | input i => exact Set.mem_insert_of_mem _ ⟨.input i, rfl⟩
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        apply Set.mem_insert_iff.mpr
        left
        rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
        rfl
      | cast j =>
        apply Set.mem_insert_of_mem
        exact ⟨.gate j, by rw [Program.wireFunction_gate, Program.wireFunction_gate,
          Program.gateFunction_gate_castSucc]⟩

theorem circuit_bound (p : Price n) (f : BooleanFunction n) :
    p.value {f} ≤ complexity interpretation (single f) := by
  apply le_complexity_iff.mpr
  intro c hc
  refine (p.mono (Set.singleton_subset_iff.mpr ?_)).trans (p.program_bound c.program)
  exact ⟨c.outputs 0, funext fun x => congrFun (hc x) 0⟩

end Price

/-! ## Sharpness

For any pool there is a single program containing it, by finiteness and
completeness of the De Morgan basis. This yields an extremal potential.
-/

theorem pool_feasible (s : Pool n) : ∃ g, ∃ c : Program signature n g,
    s ⊆ available interpretation c := by
  classical
  let e := Fintype.equivFin s
  let F := fun (x : BitString n) (i : Fin (Fintype.card s)) => (e.symm i).val x
  obtain ⟨c, hc, -⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := F)
  refine ⟨c.size, c.program, ?_⟩
  intro f hf
  let a : s := ⟨f, hf⟩
  refine ⟨c.outputs (e a), funext fun x => ?_⟩
  have h := congrFun (hc x) (e a)
  simp only [F, Equiv.symm_apply_apply] at h
  exact h

open Classical in
noncomputable def poolCost (s : Pool n) : ℕ := Nat.find (pool_feasible s)

theorem poolCost_spec (s : Pool n) : ∃ c : Program signature n (poolCost s),
    s ⊆ available interpretation c := by
  classical
  exact Nat.find_spec (pool_feasible s)

theorem poolCost_le {s : Pool n} {g : ℕ} (c : Program signature n g)
    (h : s ⊆ available interpretation c) : poolCost s ≤ g := by
  classical
  exact Nat.find_min' (pool_feasible s) ⟨c, h⟩

noncomputable def optimalPrice (n : ℕ) : Price n where
  value := poolCost
  mono := by
    intro s t h
    obtain ⟨c, hc⟩ := poolCost_spec t
    exact poolCost_le c (h.trans hc)
  free := Nat.eq_zero_of_le_zero (poolCost_le .empty (inputs_subset_available .empty))
  step := by
    intro s o v hv
    obtain ⟨c, hc⟩ := poolCost_spec s
    obtain ⟨_, d, hd, keep, hout⟩ := Synthesis.gate (I := interpretation) o v hv _ c hc
    exact (poolCost_le d (Set.insert_subset (Set.singleton_subset_iff.mp hout)
      (hc.trans keep))).trans hd

/-- Pointwise duality. The maximizing price is shared by all targets. -/
theorem greatest_price (s : Pool n) (p : Price n) :
    p.value s ≤ (optimalPrice n).value s := by
  obtain ⟨c, hc⟩ := poolCost_spec s
  exact (p.mono hc).trans (p.program_bound c)

theorem optimalPrice_singleton (f : BooleanFunction n) :
    (optimalPrice n).value {f} = complexity interpretation (single f) := by
  refine le_antisymm ((optimalPrice n).circuit_bound f) ?_
  obtain ⟨c, hc⟩ := poolCost_spec ({f} : Pool n)
  obtain ⟨w, hw⟩ := mem_available.mp (Set.singleton_subset_iff.mp hc)
  exact complexity_le_of_computes ⟨c, fun _ => w⟩ (fun x => funext fun _ => hw x)

end QGCT
