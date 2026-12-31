module

public import QGCT.Masking.QueryQuotientPeriod
public import QGCT.Masking.QueryInterpolationCost
public import QGCT.Masking.QueryPairsRecovery

/-!
# Gate and submodular costs of linear substitutions and differences

The n-bit function is recovered by integrating its coordinate
differences. Each derivative may use its own collection of linear
coordinates and its own choice of linear section.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open QGCT.Voting QGCT.Batch Cslib.Circuits

def Linear (F : BitString n → BitString m) :=
  ∀ x y, F (shift x y) = shift (F x) (F y)

theorem linear_cost {F : BitString n → BitString m} (h : Linear F) :
    poolCost (coordinates F) ≤ m*(6*(n+1)) := by
  have hc (i : Fin m) : Noise.Low 2 (fun x => F x i) := by
    intro a b x
    simp only [diff,combine,translates,h _ _,shift]
    cases F a i <;> cases F b i <;> cases F x i <;> decide
  apply (range_cost _).trans
  have hu (i : Fin m) : size (fun x => F x i) ≤ 6*(n+1) := by
    have := (hc i).size
    rw [pow_one] at this
    omega
  simpa [size] using sum_le_sum (s := univ) fun i _ => hu i

structure Regular (R : Magnitude.Resource) : Prop where
  comp : ∀ {n m} (F : BitString n → BitString m), Linear F → ∀ u : BooleanFunction m,
    R (u ∘ F) ≤ m*(6*(n+1)) + R u
  step : ∀ {n} (f : BooleanFunction n) (a : BitString n), R (diff f a) ≤ 2*(n+R f)+4
  integrate : ∀ {n t} (f : BooleanFunction n), (∀ i, R (Pairs.axis f i) ≤ t) →
    R f ≤ 1+n*(t+6)

theorem gate : Regular size := by
  constructor
  · intro n m F h u
    exact (Interpolation.project_size F u).trans (Nat.add_le_add_right (linear_cost h) _)
  · intro n f i
    apply (Boolean.complexity_xor_le _ _).trans
    have := Pairs.translated_gate f i
    change size f + size (translates f i) + 4 ≤ _
    omega
  intro n t f h
  apply (Pairs.integrate f).1.trans
  apply Nat.add_le_add_left
  simpa using sum_le_sum (s := univ) fun i _ => Nat.add_le_add_right (h i) 6

theorem price : Regular batchSize := by
  constructor
  · intro n m F h u
    apply Nat.ceil_le.mpr
    apply (maximum_singleton F u).trans
    rw [Nat.cast_add]
    exact add_le_add ((maximum_cost _).trans (Nat.cast_le.mpr (linear_cost h))) (Nat.le_ceil _)
  · intro n f i
    apply Nat.ceil_le.mpr
    apply (Noise.combine_price _ _).trans
    have hh := Pairs.translated_price f i
    have hu : Pairs.score f ≤ batchSize f := Nat.le_ceil _
    push_cast
    change Pairs.score f + Pairs.score (translates f i) + 4 ≤ _
    linarith only [hh,hu,Nat.cast_nonneg (α := ℝ) n]
  intro n t f h
  apply Nat.ceil_le.mpr
  apply (Pairs.integrate f).2.trans
  push_cast
  apply add_le_add le_rfl
  have hh (i) : Pairs.score (Pairs.axis f i) ≤ (t:ℝ) := Nat.ceil_le.mp (h i)
  simpa [mul_add] using sum_le_sum (s := univ) fun i _ => add_le_add (hh i) (le_refl 6)

end Coherent.Quotients

end QGCT.Masking
