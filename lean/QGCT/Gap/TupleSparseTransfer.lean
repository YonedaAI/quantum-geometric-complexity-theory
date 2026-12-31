module

public import QGCT.Gap.TupleSparseCode

/-!
# A transfer criterion for an actual family of DAG costs

The encoded target has cheap exchange runs relative to the
old pool. The reverse estimate only needs to recover ordinary
cost, with a permitted additive term paid by the old runs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


variable {U : Pool m} {a b c z : ℕ}

structure Transfer (S : Pool n) (U : Pool m) (a b c : ℕ) : Prop where
  forward (N : ℕ) : batchCost U N ≤ a*batchCost S N
  reverse (N : ℕ) : N*poolCost S ≤ b*(N*poolCost U)+c*batchCost S N

theorem Transfer.pull (h : Transfer S U a b c) (hU : N*poolCost U ≤ z*batchCost U N) :
    N*poolCost S ≤ (a*b*z+c)*batchCost S N := by
  apply (h.reverse N).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left b
    (hU.trans (Nat.mul_le_mul_left z (h.forward N)))) _).trans_eq
  ring

theorem Transfer.factor (h : Transfer S U a b c) (hd : HasFactor U z) :
    HasFactor S (a*b*z+c) := by
  rw [hasFactor_iff_runs]
  intro N t ht
  exact (h.pull (hd.bound N)).trans (Nat.mul_le_mul_left _ (batchCost_le ht))

theorem Transfer.batch (h : Transfer S U a b c) (N : ℕ) :
    poolCost S * batchCost U N ≤ (a*b+c)*poolCost U*batchCost S N := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · have hh := batchCost_upper U 0
    rw [zero_mul] at hh
    simp [Nat.eq_zero_of_le_zero hh]
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← Nat.mul_assoc]
  apply (Nat.mul_le_mul_right _ (h.reverse N)).trans
  rw [add_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (h.forward N))
    (Nat.mul_le_mul_left _ (batchCost_upper U N))).trans_eq
  ring

theorem Transfer.price (h : Transfer S U a b c) :
    poolCost S * maximumPrice U ≤ ((a*b+c:ℕ):ℝ) * poolCost U * maximumPrice S := by
  apply le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (average_tendsto_price U))
    (tendsto_const_nhds.mul (average_tendsto_price S))
  apply Filter.Eventually.of_forall
  intro N
  change poolCost S * ((batchCost U N:ℝ)/N) ≤
    ((a*b+c:ℕ):ℝ) * poolCost U * ((batchCost S N:ℝ)/N)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.batch N) (Nat.cast_nonneg _)

theorem Transfer.mono {a' b' c' : ℕ} (h : Transfer S U a b c)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : Transfer S U a' b' c' where
  forward N := (h.forward N).trans (Nat.mul_le_mul_right _ ha)
  reverse N := (h.reverse N).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hb)
    (Nat.mul_le_mul_right _ hc))

end Sparse

end QGCT.Gap.Tuple