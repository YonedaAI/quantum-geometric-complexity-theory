module

public import QGCT.Gap.InversionPeriod
public import CslibFrontier.Foundations.Data.BitString.Parity.Weight

/-!
# Sharp singleton examples from parity

On 2^(r+2) inputs the ordinary inversion count is r+2, but the
optimal batch average is r+1+2^(-r). The minimum exact batch size
is 2^r. The saving can approach one negation arbitrarily closely.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k r : ℕ}

def prefixOnes (n k : ℕ) : BitString n := fun i => decide (i.val < k)

theorem prefix_weight (hk : k ≤ n) : BitString.weight (prefixOnes n k) = k := by
  unfold BitString.weight
  calc
    _ = (range k).card := by
      apply card_bij (fun i _ => i.val)
      · intro i hi
        exact mem_range.mpr (of_decide_eq_true (mem_filter.mp hi).2)
      · intro i _ j _ h
        exact Fin.ext h
      intro j hj
      have he := mem_range.mp hj
      exact ⟨⟨j,he.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,decide_eq_true he⟩,rfl⟩
    _ = _ := card_range _

theorem parity_rank_lower (hk : k ≤ n) :
    k/2 ≤ decreaseTo (panel {parity n}) (prefixOnes n k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hp : prefixOnes n k ≤ prefixOnes n (k+1) := by
      intro i
      rw [Bool.le_iff_imp]
      simp only [prefixOnes,decide_eq_true_eq]
      omega
    have hr := isDescentRank_decreaseTo (panel {parity n})
    have hu : decreaseTo (panel {parity n}) (prefixOnes n k) ≤
        decreaseTo (panel {parity n}) (prefixOnes n (k+1)) := hr.monotone hp
    have hh := ih (by omega)
    by_cases he : k%2 = 1
    · have hg : decreaseTo (panel {parity n}) (prefixOnes n k) ≠
          decreaseTo (panel {parity n}) (prefixOnes n (k+1)) := by
        intro ht
        have hf := panel_le.mp (hr.preserves_eq hp ht) _ (Set.mem_singleton (parity n))
        change parity n (prefixOnes n k) = true → parity n (prefixOnes n (k+1)) = true at hf
        simp only [parity_eq_decide_weight,prefix_weight hk,
          prefix_weight (show k ≤ n by omega),decide_eq_true_eq] at hf
        omega
      omega
    omega

theorem parity_decrease (n : ℕ) : decrease (panel {parity n}) = n/2 := by
  apply le_antisymm
  · apply decrease_le_of_descentRank (rank := fun x => BitString.weight x / 2)
    · refine ⟨fun _ _ h => Nat.div_le_div_right (BitString.monotone_weight h),?_⟩
      intro x y h he
      apply panel_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      simp only [parity_eq_decide_weight,decide_eq_true_eq]
      have hh := BitString.monotone_weight (show x ≤ y from h)
      omega
    intro x
    exact Nat.div_le_div_right (BitString.weight_le_length _)
  exact (parity_rank_lower le_rfl).trans (decreaseTo_le_decrease _ _)

def powerParity (r : ℕ) := parity (2^(r+2))

theorem power_decrease (r : ℕ) : decrease (panel {powerParity r}) = 2^(r+1) := by
  rw [powerParity,parity_decrease,pow_succ 2 (r+1)]
  omega

theorem power_level (r : ℕ) : level (2^(r+1)) = r+1 := by
  apply (Nat.log_eq_iff (Or.inl (by omega))).mpr
  rw [pow_succ 2 (r+1)]
  have hp := Nat.two_pow_pos r
  rw [pow_succ]
  omega

theorem power_slots (r : ℕ) : slots (2^(r+1)) = 2^r := by
  rw [slots,pow_succ]
  have hp := Nat.two_pow_pos r
  omega

theorem power_excess (r : ℕ) : excess (2^(r+1)) = 1 := by
  rw [excess,power_level]
  omega

theorem power_batch (r N : ℕ) :
    inversionCost {powerParity r} N = N*(r+1) + N ⌈/⌉ (2^r) := by
  rw [inversion_exact (power_decrease r),power_slots,power_excess,power_level,mul_one]

theorem power_single (r : ℕ) :
    inversionCost {powerParity r} 1 = r+2 := by
  have hp := Nat.two_pow_pos r
  have hh : 1 ⌈/⌉ (2^r) = 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div,show 1+2^r-1 = 2^r by omega,Nat.div_self hp]
  rw [power_batch,hh,one_mul]

theorem power_rate (r : ℕ) :
    rate (inversionRules _) ∅ {powerParity r} = (r+1:ℝ) + 1/(2:ℝ)^r := by
  rw [inversion_rate_formula (power_decrease r),power_slots,power_excess,power_level]
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem power_period (r N : ℕ) :
    (inversionCost {powerParity r} N : ℝ) = N * rate (inversionRules _) ∅ {powerParity r}
      ↔ 2^r ∣ N := by
  rw [inversion_period (power_decrease r),period,power_slots,power_excess,Nat.gcd_one_right,
    Nat.div_one]

end QGCT.Gap.Slices
