module

public import QGCT.Quantum.ParitySample

/-!
# Every residue class contributes independent sensitivity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {f : BooleanFunction n} {T : Test f J}
    {i j : J} {a b : J → Bool} {S : Finset J}

variable [NeZero n]

variable [Fintype J] {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (J → Bool) → Advice} {z : (J → Bool) → Fin (circuit n).size → Symbol}

theorem Blocks.cost (p : Blocks T d S) (hp : Pulse.Paired T) (hr : Function.Injective T.right)
    (hd : Describes (T.signals (circuit n)) θ z) (he : Fintype.card Advice ≤ 2^h) :
    d*(S.card*volume J) ≤ d*(h*volume J) + Echo.cost z S univ := by
  have hh : Set.PairwiseDisjoint (↑(range d) : Set ℕ) (sample T S) :=
    fun _ hs _ ht hn => p.disjoint (mem_range.mp hs) (mem_range.mp ht) hn
  exact Pulse.layer_cost (C:=circuit n) hh fun _ ht =>
    Pulse.recovery_cost (fun _ _ => p.recover ht hp hr) hd he

/-- Given any h-bit shared dictionary, every local encoding of the
prefix chain must still pay for all sufficiently wide pairs. -/
theorem wide_cost [NeZero d] (hw : ∀ i ∈ S, Wide T d i)
    (hp : Pulse.Paired T) (hr : Function.Injective T.right)
    (hd : Describes (T.signals (circuit n)) θ z) (he : Fintype.card Advice ≤ 2^h) :
    d*(S.card*volume J) ≤ d*(d*(h*volume J)) + ∑ g, influence z g :=
  Pulse.color_cost (C:=circuit n) (residue T d) fun u => (blocks hw u).cost hp hr hd he

theorem lower [NeZero d] (hw : ∀ i ∈ S, Wide T d i) (hS : n ≤ 44*S.card)
    (hp : Pulse.Paired T) (hr : Function.Injective T.right)
    (hd : Describes (T.signals (circuit n)) θ z) (he : Fintype.card Advice ≤ 2^h)
    (hh : 88*d*h ≤ n) :
    d*(n*volume J) ≤ 88*∑ g, influence z g := by
  have hl := wide_cost hw hp hr hd he
  linarith only [hl,Nat.mul_le_mul_left (d*volume J) hS,Nat.mul_le_mul_left (d*volume J) hh]

end QGCT.Quantum.Parity
