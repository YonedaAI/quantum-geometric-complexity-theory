module

public import QGCT.BooleanSemantics.Circuits
public import QGCT.BooleanSemantics.Orders

/-!
# Error orders versus binary depth in CSLib programs

At a Boolean vertex use a univariate path, replacing each zero by `X`
and each one by `1-X`. The two-point invariant from `Orders` propagates
on the actual shared wires of a CSLib De Morgan program. The depth measure
charges only AND and OR gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Polynomial Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (signature interpretation Op)
open Cslib.BitString (bitVal bitPoint)

variable {n s : ℕ}

def binaryCost : Op → ℕ
  | .and | .or => 1
  | _ => 0

/-- The maximum number of binary gates on a path to each wire. -/
def binaryGates : Interpretation signature ℕ
  | .const _, _ => 0
  | .not, x => x 0
  | .and, x => max (x 0) (x 1) + 1
  | .or, x => max (x 0) (x 1) + 1

theorem binaryGates_eq : binaryGates = depthInterpretation (σ := signature) binaryCost := by
  funext op x
  cases op <;> simp [binaryGates, depthInterpretation, binaryCost, signature, Fin.foldl_succ]

/-- Binary depth of the designated output, excluding unused gates. -/
def binaryDepth (c : Circuit signature n 1) : ℕ := c.eval binaryGates (fun _ => 0) 0

variable {R : Type*} [CommRing R]

/-- Move all coordinates from a Boolean vertex towards its complement. -/
def inward (R : Type*) [CommRing R] (b : Bool) : R[X] :=
  if b then 1 - X else X

@[simp] theorem inward_constant (b : Bool) : constantCoeff (inward R b) = bitVal R b := by
  cases b <;> simp [inward]

/-- The output polynomial along the indicated path. -/
def pathOutput (R : Type*) [CommRing R] (c : Circuit signature n 1) (x : BitString n) : R[X] :=
  c.eval (liftedGates R[X]) (inward R ∘ x) 0

theorem pathOutput_constant (c : Circuit signature n 1) (x : BitString n) :
    constantCoeff (pathOutput R c x) = bitVal R (c.eval interpretation x 0) := by
  have he : constantCoeff ∘ (inward R ∘ x) = bitPoint x := funext fun i => inward_constant (x i)
  rw [pathOutput, eval_lifted_map, he, eval_lifted_bits]

variable [Nontrivial R]

private theorem const_expansion (b : Bool) :
    PairExpansion (bitVal R[X] b) (bitVal R[X] b) 0 := by
  have h₀ : BitExpansion (0 : R[X]) :=
    ⟨.inl (map_zero _), .inl rfl, .inr ⟨_, PositiveTerm.of_constant_one (by simp)⟩⟩
  have h : PairExpansion (0 : R[X]) 0 0 :=
    ⟨h₀, h₀, fun ha hb => (zero_ne_one (ha.symm.trans hb)).elim,
      fun ha hb => (zero_ne_one (ha.symm.trans hb)).elim⟩
  cases b
  · exact h
  · simpa using h.compl

theorem inward_pair (a b : Bool) : PairExpansion (inward R a) (inward R b) 0 := by
  have hx : PositiveTerm (X : R[X]) 1 := ⟨1, 1, by decide, by simp, by simp⟩
  have hb : BitExpansion (X : R[X]) :=
    ⟨.inl (by simp), .inr ⟨_, hx⟩, .inr ⟨_, PositiveTerm.of_constant_one (by simp)⟩⟩
  have hh : PairExpansion (X : R[X]) X 0 :=
    ⟨hb, hb, fun hp hq => (zero_ne_one (hp.symm.trans hq)).elim,
      fun hp hq => (zero_ne_one (hp.symm.trans hq)).elim⟩
  have he : PairExpansion (X : R[X]) (1 - X) 0 := by
    refine ⟨hb, hb.compl, fun _ _ => ?_, fun _ hq => ?_⟩
    · have h : ErrorBound (X : R[X]) 0 := ⟨1, by decide, hx⟩
      exact ⟨0, 0, le_rfl, h, by rw [sub_sub_cancel]; exact h⟩
    · simp at hq
  cases a <;> cases b
  · exact hh
  · exact he
  · exact he.symm
  · exact hh.compl

private theorem pair_gate (op : Op)
    (p q : Fin (signature.Arity op) → R[X]) (d : Fin (signature.Arity op) → ℕ)
    (h : ∀ i, PairExpansion (p i) (q i) (d i)) :
    PairExpansion (liftedGates R[X] op p) (liftedGates R[X] op q) (binaryGates op d) := by
  cases op with
  | const b => exact const_expansion b
  | not => exact (h 0).compl
  | and => exact (h 0).mul (h 1)
  | or => exact ((h 0).compl.mul (h 1).compl).compl

private theorem depth_gate (op : Op) (d : Fin (signature.Arity op) → ℕ)
    (h : ∀ i, d i ≤ s) : binaryGates op d ≤ s + 1 := by
  cases op with
  | const _ => exact Nat.zero_le _
  | not => exact (h 0).trans (Nat.le_succ _)
  | and | or => exact Nat.add_le_add_right (max_le (h 0) (h 1)) _

/-- The invariant and its size bound hold on all wires, including raw inputs
and wires that are used multiple times. -/
theorem trace_pair_depth (p : Program signature n s) (x y : BitString n)
    (w : Wire n s) :
    PairExpansion (p.trace (liftedGates R[X]) (inward R ∘ x) w)
      (p.trace (liftedGates R[X]) (inward R ∘ y) w) (p.trace binaryGates (fun _ => 0) w) ∧
    p.trace binaryGates (fun _ => 0) w ≤ s := by
  induction p with
  | empty =>
    cases w with
    | input i => exact ⟨inward_pair _ _, le_rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate s p line ih =>
    cases w with
    | input i => exact ⟨inward_pair _ _, Nat.zero_le _⟩
    | gate j =>
      cases j using Fin.lastCases with
      | cast j =>
        simp only [Program.trace_gateWire, Program.gateFunction_gate_castSucc]
        exact ⟨(ih (.gate j)).1, (ih (.gate j)).2.trans (Nat.le_succ _)⟩
      | last =>
        simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval]
        exact ⟨pair_gate line.op _ _ _ (fun i => (ih (line.wires i)).1),
          depth_gate line.op _ (fun i => (ih (line.wires i)).2)⟩

theorem pathOutput_pair_depth (c : Circuit signature n 1) (x y : BitString n) :
    PairExpansion (pathOutput R c x) (pathOutput R c y) (binaryDepth c) ∧ binaryDepth c ≤ c.size :=
  trace_pair_depth c.program x y (c.outputs 0)

end QGCT.BooleanSemantics
