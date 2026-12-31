module

public import QGCT.Gap.TupleObstruction
public import QGCT.Gap.MaskProjection
public import QGCT.Gap.ExactOrTransfer

/-!
# Compensating a decoder shortfall at every batch size

Let D be the ordinary cost of the old pool plus the decoder
budget minus the actual cost of the readout. Adjoin 3D copies
of the seven-bit predicate. Since 3⌊N/2⌋ ≥ N except at N = 1,
the result preserves every additive simultaneous saving.
The address readout is a literal restriction of this output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open PairTests.Isolation

variable {c t : ℕ} {v : Table n d} {f : BooleanFunction m}

def shortage (S : Pool n) (f : BooleanFunction m) (t : ℕ) := poolCost S + t - gates f

def compensate (S : Pool n) (f : BooleanFunction m) (t : ℕ) :=
  chain f (3*shortage S f t)

structure Extension (S : Pool n) (f : BooleanFunction m) (t : ℕ) : Prop where
  restrict (x : BitString m) : compensate S f t (Xor.includeOld m _ x) = f x
  cost : gates (compensate S f t) = poolCost S + t + 32*shortage S f t
  price : (poolCost S:ℝ) - maximumPrice S + (shortage S f t:ℝ)/2 ≤
    gates (compensate S f t) - maximumPrice {compensate S f t}
  batch (N : ℕ) : batchCost {compensate S f t} N + N*poolCost S +
      shortage S f t * (3*(N/2)-N) ≤ N*gates (compensate S f t) + batchCost S N

theorem extension (hf : ¬ Static f)
    (hp : maximumPrice {f} ≤ maximumPrice S + t)
    (hb : ∀ N, batchCost {f} N ≤ batchCost S N + N*t) :
    Extension S f t := by
  have hc : gates f ≤ poolCost S + t := by
    simpa only [batchCost_one,Slices.Lift.cost_single,one_mul] using hb 1
  have he : shortage S f t + gates f = poolCost S + t := Nat.sub_add_cancel hc
  have hg : gates (compensate S f t) = poolCost S + t + 32*shortage S f t := by
    have hh := chain_complexity hf (3*shortage S f t)
    change gates (compensate S f t) = gates f + _ at hh
    omega
  refine ⟨fun x => Xor.chain_include _ _ _,hg,?_,?_⟩
  · have h := chain_price f (3*shortage S f t)
    change maximumPrice {compensate S f t} ≤ _ at h
    rw [hg]
    push_cast at h ⊢
    linarith only [hp,h]
  intro N
  by_cases hN : N = 1
  · subst N
    simp [batchCost_one,Slices.Lift.cost_single,gates]
  have hh := chain_batch f (3*shortage S f t) N
  change batchCost {compensate S f t} N + _ ≤ _ at hh
  have hu : N ≤ 3*(N/2) := by omega
  have ht := congrArg (shortage S f t * ·) (Nat.sub_add_cancel hu)
  rw [hg]
  linarith only [hb N,hh,ht]

theorem Presents.extension (hv : Presents v f) (hf : ¬ Static f) :
    Extension (Set.range v) f (fee d) :=
  Tuple.extension hf hv.price hv.batch

theorem compensated (v : Table n d) (h : ¬ Static (flatten v)) :
    Extension (Set.range v) (flatten v) (fee d) ∧
    ∀ (a : BitString d) (x : BitString n),
      compensate (Set.range v) (flatten v) (fee d)
        (Xor.includeOld _ _ (Fin.append x a)) = v a x :=
  ⟨(presents v).extension h,fun a x => (Xor.chain_include _ _ _).trans (flatten_apply v x a)⟩

end QGCT.Gap.Tuple
