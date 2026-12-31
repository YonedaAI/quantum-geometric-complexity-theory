module

public import QGCT.Batch.Reserve
public import QGCT.Submodular.Gates

/-!
# The Boolean pool exchange system

One state is a pool of semantic Boolean functions. There are exactly four
kinds of moves. Input projections can be obtained for free from an empty
state. Forgetting functions and the two-pool union–intersection exchange
are free. An ordinary gate adds its output to one pool at cost one.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n : ℕ}

def seed (n : ℕ) : Move (Pool n) := ⟨{∅}, {inputs n}, 0⟩

def discard (S T : Pool n) : Move (Pool n) := ⟨{S}, {T}, 0⟩

def exchange (S T : Pool n) : Move (Pool n) :=
  ⟨{S} + {T}, {S ∪ T} + {S ∩ T}, 0⟩

def gate (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
    Move (Pool n) := ⟨{S}, {insert (applyGate o v) S}, 1⟩

def rules (n : ℕ) : Rules (Pool n) :=
  insert (seed n) ((univ.biUnion fun S =>
      (univ.filter fun T => T ⊆ S).image (discard (n := n) S)) ∪
    ((univ.biUnion fun S => univ.image (exchange S)) ∪
      (univ.biUnion fun S => univ.biUnion fun o : Op =>
        (univ.filter fun v => ∀ j, v j ∈ S).image (gate S o))))

theorem mem_rules (m : Move (Pool n)) :
    m ∈ rules n ↔ m = seed n ∨
      (∃ S T, T ⊆ S ∧ discard S T = m) ∨
      (∃ S T, exchange S T = m) ∨
      (∃ S o v, (∀ j, v j ∈ S) ∧ gate S o v = m) := by
  simp [rules]

theorem conservative (n : ℕ) : Conservative (rules n) := by
  intro m hm
  rcases (mem_rules m).mp hm with rfl | ⟨S, T, _, rfl⟩ | ⟨S, T, rfl⟩ | ⟨S, o, v, _, rfl⟩
  all_goals simp [seed, discard, exchange, gate]

theorem seed_run (n : ℕ) : Run (rules n) {∅} {inputs n} 0 :=
  Run.single (seed n) ((mem_rules _).mpr (Or.inl rfl))

theorem discard_run {S T : Pool n} (h : T ⊆ S) : Run (rules n) {S} {T} 0 :=
  Run.single (discard S T) ((mem_rules _).mpr (Or.inr (Or.inl ⟨S, T, h, rfl⟩)))

theorem exchange_run (S T : Pool n) :
    Run (rules n) ({S} + {T}) ({S ∪ T} + {S ∩ T}) 0 :=
  Run.single (exchange S T) ((mem_rules _).mpr (Or.inr (Or.inr (Or.inl ⟨S, T, rfl⟩))))

theorem gate_run (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : Run (rules n) {S} {insert (applyGate o v) S} 1 :=
  Run.single (gate S o v) ((mem_rules _).mpr (Or.inr (Or.inr (Or.inr ⟨S, o, v, hv, rfl⟩))))

/-- A shared program is executable in one pool with the same number of
paid operations. Unused wires may be forgotten immediately. -/
theorem program_run {g : ℕ} (c : Program signature n g) :
    Run (rules n) {∅} {available interpretation c} g := by
  induction c with
  | empty =>
    suffices available interpretation (.empty : Program signature n 0) ⊆ inputs n from
      (seed_run n).trans (discard_run this)
    rintro _ ⟨w, rfl⟩
    cases w with
    | input i => exact ⟨i, rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate g c line ih =>
    let S := available interpretation c
    let v := fun i => c.wireFunction interpretation (line.wires i)
    have hv : ∀ i, v i ∈ S := fun i => ⟨line.wires i, rfl⟩
    refine (ih.trans (gate_run S line.op v hv)).trans (discard_run ?_)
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

theorem pool_run (T : Pool n) : Run (rules n) {∅} {T} (poolCost T) := by
  obtain ⟨c, hc⟩ := poolCost_spec T
  exact (program_run c).trans (discard_run hc)

theorem access (n : ℕ) : Access (rules n) ∅ where
  prepare T := ⟨poolCost T, pool_run T⟩
  reset _ := discard_run (Set.empty_subset _)

/-- Signed rational prices before subtracting the value of the empty pool. -/
structure Admissible (p : Pool n → ℚ) : Prop where
  free : p (inputs n) ≤ p ∅
  mono : Monotone p
  square (S T : Pool n) : p (S ∪ T) + p (S ∩ T) ≤ p S + p T
  step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : p (insert (applyGate o v) S) ≤ p S + 1

theorem feasible_iff (p : Pool n → ℚ) : Feasible (rules n) p ↔ Admissible p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [load_single, Nat.cast_zero, add_zero] using (seed_run n).sound h
    · intro S T hs
      simpa only [load_single, Nat.cast_zero, add_zero] using (discard_run hs).sound h
    · intro S T
      simpa only [load_add, load_single, Nat.cast_zero, add_zero] using (exchange_run S T).sound h
    · intro S o v hv
      simpa only [load_single, Nat.cast_one] using (gate_run S o v hv).sound h
  · intro h m hm
    rcases (mem_rules m).mp hm with rfl | ⟨S, T, ht, rfl⟩ | ⟨S, T, rfl⟩ | ⟨S, o, v, hv, rfl⟩
    · simpa only [seed, load_single, Nat.cast_zero, add_zero] using h.free
    · simpa only [discard, load_single, Nat.cast_zero, add_zero] using h.mono ht
    · simpa only [exchange, load_add, load_single, Nat.cast_zero, add_zero] using h.square S T
    · simpa only [gate, load_single, Nat.cast_one] using h.step S o v hv

end QGCT.Batch
