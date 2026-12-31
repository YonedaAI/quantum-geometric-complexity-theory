module

public import QGCT.Gap.BranchJump

/-!
# Threshold and majority prices in the full circuit model

The same bound holds for the two tie conventions, for the
unrestricted submodular price, and for the average paid by
every nonempty simultaneous computation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ}

def central (n : ℕ) : ℝ := (6*n-5-Real.sqrt (4*n+1))/4

theorem central_le (hk : 2*k ≤ n) (hl : n ≤ 2*k+2) :
    central n ≤ score n k := by
  have h₁ : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
  have h₂ : (n:ℝ) ≤ 2*k+2 := by exact_mod_cast hl
  have h₃ : error n k ≤ 4*n+1 := by
    unfold error
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  unfold central score
  linarith only [Real.sqrt_le_sqrt h₃]

theorem threshold_lower (hk : k < n) :
    Lower {Cslib.threshold n (k+1)} (score n k) :=
  jump_lower (φ := fun i => decide (k+1 ≤ i)) hk (by simp [Jump])

theorem central_lower {φ : ℕ → Bool} (hn : 0 < n) (hk : 2*k ≤ n) (hl : n ≤ 2*k+2) (hu : Jump φ k) :
    Lower {symmetric n φ} (central n) :=
  (jump_lower (by omega : k < n) hu).mono (central_le hk hl)

theorem majority_lower (n : ℕ) : Lower {Cslib.majority n} (central n) := by
  by_cases hn : 0 < n
  · let k := (n+1)/2 - 1
    rw [Cslib.majority,show (n+1)/2 = k+1 by unfold k; omega]
    exact (threshold_lower (k := k) (by unfold k; omega)).mono
      (central_le (by unfold k; omega) (by unfold k; omega))
  exact (Lower.zero _).mono (by simp [show n = 0 by omega,central]; norm_num)

theorem strict_majority_lower (n : ℕ) : Lower {Cslib.strictMajority n} (central n) := by
  by_cases hn : 0 < n
  · exact (threshold_lower (k := n/2) (by omega)).mono (central_le (by omega) (by omega))
  exact (Lower.zero _).mono (by simp [show n = 0 by omega,central]; norm_num)

theorem majority_price (n : ℕ) :
    central n ≤ maximumPrice {Cslib.majority n} ∧ central n ≤ maximumPrice {Cslib.strictMajority n} :=
  ⟨(majority_lower n).price,(strict_majority_lower n).price⟩

theorem Lower.all_batches {S : Pool n} {r : ℝ} (h : Lower S r) (N : ℕ) :
    (N : ℝ)*r + inversionCost S N ≤ (batchCost S N : ℝ) := by
  have ht : (binCost S N : ℝ)+inversionCost S N ≤ (batchCost S N:ℝ) := by
    exact_mod_cast combined S N
  apply le_trans _ ht
  exact add_le_add_left (by
    by_cases hp : 0 < N
    · exact h N hp
    simp [show N = 0 by omega]) _

theorem majority_batch (n N : ℕ) :
    (N:ℝ)*central n ≤ (batchCost {Cslib.majority n} N : ℝ) ∧
      (N:ℝ)*central n ≤ (batchCost {Cslib.strictMajority n} N : ℝ) :=
  ⟨le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ((majority_lower n).all_batches N),
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ((strict_majority_lower n).all_batches N)⟩

theorem majority_ordinary (n : ℕ) :
    central n ≤ (complexity interpretation (single (Cslib.majority n)):ℝ) ∧
      central n ≤ (complexity interpretation (single (Cslib.strictMajority n)):ℝ) := by
  simpa only [singleton_cost_one,Nat.cast_one,one_mul] using majority_batch n 1

end QGCT.Gap.Slices.Branch
