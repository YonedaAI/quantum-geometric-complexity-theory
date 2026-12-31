module

public import QGCT.Gap.BranchParity

/-!
# From restriction bounds to unrestricted submodular prices

A bound that holds uniformly at every positive batch size also
bounds the limiting rate. The exact inversion rate can be added
before invoking finite exchange duality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N : ℕ} {S : Pool n} {r : ℝ}

def Lower (S : Pool n) (r : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → (N : ℝ)*r ≤ binCost S N

theorem Lower.maximum (h : Lower S r) :
    r + rate (inversionRules n) ∅ S ≤ maximumPrice S := by
  rw [maximumPrice_eq_rate]
  refine le_ciInf fun N => ?_
  have hp : (0:ℝ) < ((N+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hi := (le_div_iff₀ hp).mp (rate_le (inversionRules n) ∅ S N)
  have hh : (binCost S (N+1):ℝ) + inversionCost S (N+1) ≤ batchCost S (N+1) := by
    exact_mod_cast combined S (N+1)
  rw [batchCost_eq] at hh
  apply (le_div_iff₀ hp).mpr
  unfold inversionCost at hh
  linarith only [hi,h (N+1) (Nat.succ_pos _),hh]

theorem Lower.price (h : Lower S r) : r ≤ maximumPrice S := by
  apply le_trans _ h.maximum
  exact le_add_of_nonneg_right (le_ciInf fun _ => averageCost_nonneg _ _ _ _)

theorem Lower.ordinary (h : Lower S r) :
    r + inversionCost S 1 ≤ (poolCost S : ℝ) := by
  have ht : (binCost S 1 : ℝ) + inversionCost S 1 ≤ batchCost S 1 := by
    exact_mod_cast combined S 1
  rw [batchCost_one] at ht
  exact (add_le_add_left (by simpa using h 1 Nat.one_pos) _).trans ht

theorem Lower.ordinary_single {f : BooleanFunction n} (h : Lower {f} r) :
    r + Nat.clog 2 (decrease (panel {f})+1) ≤
      (complexity interpretation (single f) : ℝ) := by
  have ht := h.ordinary
  rwa [← batchCost_one,singleton_cost_one,LocalCoverage.inversion_at_one] at ht

theorem Lower.project {S : Pool (n+1)} {l r : ℝ} {x : BitString n}
    (h : Has Strong x S) (hl : Lower (side false S) l) (hr : Lower (side true S) r) :
    Lower S ((l+r+3)/2) := by
  intro N hp
  have ht : (binCost (side false S) N : ℝ) + binCost (side true S) N + 3*N ≤
      2*(binCost S N:ℝ) := by exact_mod_cast strong_lower h N
  linarith only [ht,hl N hp,hr N hp]

def factor (n : ℕ) : ℝ := (2:ℝ)^n / (2^n-1)

theorem factor_lower (hn : 0 < n) (N : ℕ) : N*factor n ≤ (fullDemand n N:ℝ) := by
  have hp : (1:ℝ) < 2^n := by exact_mod_cast Nat.one_lt_two_pow hn.ne'
  rw [factor,← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hp),mul_comm,mul_comm (fullDemand n N:ℝ)]
  have hu := (demand_le (n := n) (N := N) hn).mp le_rfl
  have hx : (1:ℕ) ≤ 2^n := (Nat.one_lt_two_pow hn.ne').le
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hx,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr hu

def parityPrice (n : ℕ) : ℝ := ∑ k ∈ range (n-1), (3/2)*factor (k+1)

theorem parity_lower (n : ℕ) : Lower {parity n} (parityPrice n) := by
  intro N _
  apply le_trans _ (Nat.cast_le.mpr (parity_sum n N))
  unfold parityPrice paritySum
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro k _
  have hh : 3*(fullDemand (k+1) N:ℝ) ≤ 2*(((3*fullDemand (k+1) N+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show 3*fullDemand (k+1) N ≤ 2*((3*fullDemand (k+1) N + 1)/2) by omega)
  linarith only [hh,factor_lower (n := k+1) (Nat.succ_pos _) N]

theorem parity_price (n : ℕ) :
    parityPrice n + (level (n/2) + (excess (n/2):ℝ)/slots (n/2)) ≤
      maximumPrice {parity n} := by
  apply le_trans _ (parity_lower n).maximum
  rw [inversion_rate_formula (parity_decrease n)]
  have hp := (Nat.cast_pos (α := ℝ)).mpr (slots_pos (n/2))
  push_cast
  exact le_of_eq (by field_simp)

end QGCT.Gap.Slices.Branch
