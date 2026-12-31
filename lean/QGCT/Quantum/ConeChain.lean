module

public import QGCT.Quantum.ConeSaturation

/-!
# A repeated disjunction chain

This ordinary CSLib circuit will witness a limitation of the boundary
inequalities. Each gate joins a fresh occurrence of an input with the
previous wire. Every gate is live and the final output is a disjunction.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Cone

variable {n : ℕ}

/-- The cone recursion computes CSLib's syntactic wire support. -/
theorem inputs_eq (C : Circuit signature n 1) (w : Wire n C.size) :
    inputs C w = C.program.wireSupport w := by
  cases w with
  | input i => rw [inputs,Program.wireSupport_input]
  | gate g =>
    rw [inputs,Program.wireSupport,C.program.trace_gate]
    unfold supportInterpretation
    apply biUnion_congr rfl
    intro a _
    exact inputs_eq C ((C.program.lines g).wires a)
termination_by w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

namespace Chain

variable (u : ℕ → Fin n)

def lastWire : (k : ℕ) → Wire n k
  | 0 => .input (u 0)
  | k+1 => .gate (Fin.last k)

def step (k : ℕ) : Line signature n k :=
  ⟨.or,fun j => if j.val = 0 then .input (u (k+1)) else lastWire u k⟩

def chain : (k : ℕ) → Program signature n k
  | 0 => .empty
  | k+1 => (chain k).gate (step u k)

def circuit (k : ℕ) : Circuit signature n 1 := ⟨chain u k,fun _ => lastWire u k⟩

lemma support (k : ℕ) {s : ℕ} (hs : s ≤ k) :
    u s ∈ (chain u k).wireSupport (lastWire u k) := by
  induction k with
  | zero =>
    have : s = 0 := by omega
    simp [this,chain,lastWire]
  | succ k ih =>
    rw [chain,lastWire,Program.wireSupport_gate_last,Line.mem_inputSupport]
    by_cases h : s = k+1
    · subst s
      exact ⟨(0 : Fin 2),mem_singleton_self _⟩
    · exact ⟨(1 : Fin 2),ih (by omega)⟩

lemma occurrence {t k : ℕ} (ht : 1 ≤ t) (hk : t ≤ k) :
    ∃ g : Fin k, (∃ a, ((chain u k).lines g).wires a = .input (u t)) ∧
      ∀ s ≤ t, u s ∈ (chain u k).wireSupport (.gate g) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : t = k+1
    · subst t
      refine ⟨Fin.last k,?_,fun s hs => support u (k+1) hs⟩
      rw [chain,Program.lines_gate_last]
      exact ⟨(0 : Fin 2),rfl⟩
    obtain ⟨g,⟨a,ha⟩,hs⟩ := ih (by omega)
    refine ⟨g.castSucc,?_,fun s h => ?_⟩
    · rw [chain,Program.lines_gate_castSucc]
      refine ⟨a,?_⟩
      rw [Line.mapWires_wires,ha,Wire.Renaming.castSucc_apply,Wire.castSucc_input]
    · change u s ∈ ((chain u k).gate (step u k)).wireSupport (Wire.gate g).castSucc
      rw [Program.wireSupport_gate_castSucc]
      exact hs s h

lemma live (k : ℕ) (g : Fin k) : Wire.gate g = lastWire u k ∨
    ∃ j : Fin k, ∃ a, ((chain u k).lines j).wires a = .gate g := by
  induction k with
  | zero => exact Fin.elim0 g
  | succ k ih =>
    induction g using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast g =>
      right
      rcases ih g with h | ⟨j,a,h⟩
      · refine ⟨Fin.last k,?_⟩
        rw [chain,Program.lines_gate_last]
        refine ⟨(1 : Fin 2),?_⟩
        change (Wire.Renaming.castSucc (lastWire u k)) = Wire.gate g.castSucc
        rw [← h,Wire.Renaming.castSucc_apply,Wire.castSucc_gate]
      · refine ⟨j.castSucc,?_⟩
        rw [chain,Program.lines_gate_castSucc]
        refine ⟨a,?_⟩
        rw [Line.mapWires_wires,h,Wire.Renaming.castSucc_apply,Wire.castSucc_gate]

lemma no_dead (k : ℕ) : (circuit u k).NoDeadGates := by
  intro g h
  rcases live u k g with he | ⟨j,a,ha⟩
  · exact (circuit u k).mem_outputsFinset.mpr ⟨0,he.symm⟩
  · exact ((circuit u k).outDeg_eq_zero_iff.mp h ⟨j,a⟩ ha).elim

lemma value (x : BitString n) (k : ℕ) :
    (chain u k).trace interpretation x (lastWire u k) = true ↔ ∃ s ≤ k, x (u s) = true := by
  induction k with
  | zero => simp [chain,lastWire,Program.trace]
  | succ k ih =>
    rw [chain,lastWire,Program.trace_gateWire,Program.gateFunction_gate_last]
    change (x (u (k+1)) || (chain u k).trace interpretation x (lastWire u k)) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨s,hs,h⟩)
      · exact ⟨_,le_rfl,h⟩
      · exact ⟨s,hs.trans (Nat.le_succ _),h⟩
    · rintro ⟨s,hs,h⟩
      rcases hs.eq_or_lt with rfl | hlt
      · exact Or.inl h
      exact Or.inr ⟨_,by omega,h⟩

end Chain
end QGCT.Quantum.Cone
