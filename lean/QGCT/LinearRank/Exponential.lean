module

public import QGCT.LinearRank.Separation

/-!
# Explicit exponential gap

The lower bound in terms of the width retains its nearly square-root
rate. For a simple denominator-free statement, 142 input bits suffice
to force an Ingleton violation larger than 2 to the power ⌊n/4⌋ in
gate units.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical
open Cslib Finset
open QGCT.Balance (width budget)

variable {n : ℕ}

theorem cubic_le_pow {m : ℕ} (hm : 71 ≤ m) :
    19000000 * (2*m+1) * (19000000 * (2*m+1)) * (2 * (2*m+11)) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    linarith only [ih, hm, Nat.mul_le_mul_left m hm, Nat.zero_le (m * m * m)]

theorem width_exp (hn : 142 ≤ n) : 19000000 * n * 2^(n/4) ≤ width n := by
  rw [Balance.width_iff]
  have hc : 19000000 * n * (19000000 * n) * (2 * (n+10)) ≤ 2^(n/2) := by
    apply le_trans _ (cubic_le_pow (show 71 ≤ n/2 by omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  calc
    _ = 19000000 * n * (19000000 * n) * (2 * (n+10)) * (2^(n/4) * 2^(n/4)) := by ring
    _ ≤ 2^(n/2) * (2^(n/4) * 2^(n/4)) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^n := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Any gap passing the quantitative width comparison also exceeds
the explicit exponential lower bound. -/
theorem gap_exp (hn : 142 ≤ n) {B G : ℝ} (hb : 0 ≤ B)
    (hw : (width n : ℝ) * B < 19000000 * n * G) :
    (2 : ℝ)^(n/4) * B < G := by
  have h₀ : (19000000 : ℝ) * n * 2^(n/4) ≤ width n := by exact_mod_cast width_exp hn
  have h₁ := (mul_le_mul_of_nonneg_right h₀ hb).trans_lt hw
  rw [mul_assoc] at h₁
  exact lt_of_mul_lt_mul_left h₁ (by positivity)

/-- Starting at 142 inputs the same price has near-square-root scores
and an exponential violation on a single two-function test. -/
theorem near_sqrt_exponential (hn : 142 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4 * p.value {f} < width n * budget n).card ≤ n + 2^(2^n / 2) ∧
      ∃ (Z : Pool n) (X Y : BooleanFunction n),
        let ξ := p.realRank.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
        p.realRank.LocalIngleton ξ ∧ (2 : ℝ)^(n/4) * budget n < ξ := by
  obtain ⟨p, hp, Z, X, Y, hi, _, hw⟩ := near_sqrt_violation (show 75 ≤ n by omega)
  exact ⟨p, hp, Z, X, Y, hi, gap_exp hn (Nat.cast_nonneg _) hw⟩

theorem near_sqrt_exponential_excess (hn : 142 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4 * p.value {f} < width n * budget n).card ≤ n + 2^(2^n / 2) ∧
      ∃ (Z : Pool n) (X Y : BooleanFunction n),
        2^(n/4) * budget n <
          p.excess (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z) := by
  obtain ⟨p, hp, Z, X, Y, _, he⟩ := near_sqrt_exponential hn
  refine ⟨p, hp, Z, X, Y, ?_⟩
  exact_mod_cast he.trans_le (p.gap_le_excess _ _ _ _)

end QGCT.LinearRank
