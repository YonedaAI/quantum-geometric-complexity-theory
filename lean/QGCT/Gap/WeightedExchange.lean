module

public import QGCT.Gap.NotPrices

/-!
# Charging operations individually in the Boolean exchange model

Every operation is assigned a fixed nonnegative integer cost. The
free steps remain input initialization, discarding and pairwise
union-intersection. A shared program is replayed at exactly its native
weighted cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ}

variable (w : Op → ℕ)

def weightedGate (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
    Move (Pool n) := ⟨{S}, {insert (applyGate o v) S}, w o⟩

def weightedRules (n : ℕ) : Rules (Pool n) :=
  insert (seed n) ((univ.biUnion fun S =>
      (univ.filter fun T => T ⊆ S).image (discard (n := n) S)) ∪
    ((univ.biUnion fun S => univ.image (exchange S)) ∪
      (univ.biUnion fun S => univ.biUnion fun o : Op =>
        (univ.filter fun v => ∀ j, v j ∈ S).image (weightedGate w S o))))

theorem mem_weightedRules (m : Move (Pool n)) :
    m ∈ weightedRules w n ↔ m = seed n ∨
      (∃ S T, T ⊆ S ∧ discard S T = m) ∨
      (∃ S T, exchange S T = m) ∨
      (∃ S o v, (∀ j, v j ∈ S) ∧ weightedGate w S o v = m) := by
  simp [weightedRules]

theorem weighted_conservative (n : ℕ) : Conservative (weightedRules w n) := by
  intro m hm
  rcases (mem_weightedRules w m).mp hm with rfl | ⟨S, T, _, rfl⟩ | ⟨S, T, rfl⟩ | ⟨S, o, v, _, rfl⟩
  all_goals simp [seed, Batch.discard, exchange, weightedGate]

theorem weighted_seed_run (n : ℕ) : Run (weightedRules w n) {∅} {inputs n} 0 :=
  Run.single (seed n) ((mem_weightedRules w _).mpr (Or.inl rfl))

theorem weighted_discard_run {S T : Pool n} (h : T ⊆ S) : Run (weightedRules w n) {S} {T} 0 :=
  Run.single (discard S T) ((mem_weightedRules w _).mpr (Or.inr (Or.inl ⟨S, T, h, rfl⟩)))

theorem weighted_exchange_run (S T : Pool n) :
    Run (weightedRules w n) ({S} + {T}) ({S ∪ T} + {S ∩ T}) 0 :=
  Run.single (exchange S T) ((mem_weightedRules w _).mpr (Or.inr (Or.inr (Or.inl ⟨S, T, rfl⟩))))

theorem weighted_gate_run (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : Run (weightedRules w n) {S} {insert (applyGate o v) S} (w o) :=
  Run.single (weightedGate w S o v) ((mem_weightedRules w _).mpr (Or.inr (Or.inr (Or.inr ⟨S, o, v, hv, rfl⟩))))

/-- A shared program is executable in one pool with the same total
weighted gate cost. Unused wires may be forgotten immediately. -/
theorem weighted_program_run {g : ℕ} (c : Program signature n g) :
    Run (weightedRules w n) {∅} {available interpretation c} (c.cost w) := by
  induction c with
  | empty =>
    suffices available interpretation (.empty : Program signature n 0) ⊆ inputs n from
      (weighted_seed_run w n).trans (weighted_discard_run w this)
    rintro _ ⟨w, rfl⟩
    cases w with
    | input i => exact ⟨i, rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate g c line ih =>
    let S := available interpretation c
    let v := fun i => c.wireFunction interpretation (line.wires i)
    have hv : ∀ i, v i ∈ S := fun i => ⟨line.wires i, rfl⟩
    refine (ih.trans (weighted_gate_run w S line.op v hv)).trans (weighted_discard_run w ?_)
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

theorem weighted_access (n : ℕ) : Access (weightedRules w n) ∅ where
  prepare T := by
    obtain ⟨c,hc⟩ := poolCost_spec T
    exact ⟨_,(weighted_program_run w c).trans (weighted_discard_run w hc)⟩
  reset _ := weighted_discard_run w (Set.empty_subset _)

structure WeightedAdmissible (p : Pool n → ℚ) : Prop where
  free : p (inputs n) ≤ p ∅
  mono : Monotone p
  square (S T : Pool n) : p (S ∪ T) + p (S ∩ T) ≤ p S + p T
  step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : p (insert (applyGate o v) S) ≤ p S + w o

theorem weighted_feasible_iff (p : Pool n → ℚ) :
    Feasible (weightedRules w n) p ↔ WeightedAdmissible w p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [load_single,Nat.cast_zero,add_zero] using (weighted_seed_run w n).sound h
    · intro S T hs
      simpa only [load_single,Nat.cast_zero,add_zero] using (weighted_discard_run w hs).sound h
    · intro S T
      simpa only [load_add,load_single,Nat.cast_zero,add_zero] using
        (weighted_exchange_run w S T).sound h
    · intro S o v hv
      simpa only [load_single] using (weighted_gate_run w S o v hv).sound h
  · intro h m hm
    rcases (mem_weightedRules w m).mp hm with rfl | ⟨S,T,ht,rfl⟩ | ⟨S,T,rfl⟩ | ⟨S,o,v,hv,rfl⟩
    · simpa only [seed,load_single,Nat.cast_zero,add_zero] using h.free
    · simpa only [Batch.discard,load_single,Nat.cast_zero,add_zero] using h.mono ht
    · simpa only [exchange,load_add,load_single,Nat.cast_zero,add_zero] using h.square S T
    · simpa only [weightedGate,load_single] using h.step S o v hv

theorem weighted_circuit_run {m : ℕ} {F : BitString n → BitString m}
    {c : Circuit signature n m} (hc : c.Computes interpretation F) :
    Run (weightedRules w n) {∅} {Voting.coordinates F} (c.program.cost w) := by
  refine (weighted_program_run w c.program).trans (weighted_discard_run w ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨c.outputs i,funext fun x => congrFun (hc x) i⟩

end QGCT.Gap.Slices
