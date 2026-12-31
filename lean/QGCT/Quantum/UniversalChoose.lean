module

public import QGCT.Quantum.CounterEntropyObstruction
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting small input and output subsets
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

/-- A convenient binomial estimate from one term of the binomial theorem. -/
lemma choose_bound (hn : 0 < n) (hk : 0 < k) (he : k ≤ n) :
    (n.choose k : ℝ) ≤ (3*n/k : ℝ)^k := by
  let x := (k:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hl : x^k * (n.choose k : ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa using single_le_sum
      (s:=range (n+1)) (f:=fun i => x^i * (1:ℝ)^(n-i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le he))
  have hu : (x+1)^n ≤ (3:ℝ)^k := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n)
    rw [← Real.exp_natCast_mul,show (n:ℝ)*x = (k:ℝ)*1 from by unfold x;field_simp,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  apply le_of_mul_le_mul_left _ (pow_pos hx k)
  rw [← mul_pow,show x*((3:ℝ)*n/k) = 3 from by unfold x;field_simp]
  exact hl.trans hu

lemma quarter_tail (n : ℕ) : ∑ s ∈ range n, ((1:ℝ)/4)^(s+1) < 1 := by
  have h : ∑ s ∈ range n, ((1:ℝ)/4)^(s+1) ≤ 1/2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ _ (_+1)]
      rw [← sum_mul]
      linarith only [ih]
  exact h.trans_lt (by norm_num)


end QGCT.Quantum.Universal
