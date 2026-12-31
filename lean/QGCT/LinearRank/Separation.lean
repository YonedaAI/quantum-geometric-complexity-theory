module

public import QGCT.LinearRank.Integral
public import QGCT.Submodular.Scale

/-!
# A quantitative separation inside the cone of submodular prices

The near-square-root construction gives one price with a large score on
almost every truth table. Starting at 75 inputs, every price with even
one such score has a strict AND–OR Ingleton violation. The lower bound
on its size, in gate units, is the width divided by 19 million times
the input length. It already exceeds ten gate units at the threshold.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical
open Cslib Finset
open QGCT.Balance (width budget)

variable {n b : ℕ}

/-- A useful explicit comparison at the first length where these constants
suffice. The induction works directly with the integer square root. -/
theorem width_linear (hn : 75 ≤ n) : 198000000 * n ≤ width n := by
  rw [Balance.width_iff]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    linarith only [ih, hn, Nat.mul_le_mul_left n hn, Nat.zero_le (n * n * n)]

theorem gap_lower {N B W G : ℝ} (hn : 75 ≤ N) (hb : 0 < B) (hw : 198000000 * N ≤ W)
    (h : W * B ≤ 4 * ((39258180 * N + 6) * B + 978120 * N * G)) :
    10 * B < G ∧ W * B < 19000000 * N * G := by
  have hn' := mul_le_mul_of_nonneg_right hn hb.le
  have hw' := mul_le_mul_of_nonneg_right hw hb.le
  have hx : W * B < 19000000 * N * G := by linarith
  have hy : N * (10 * B) < N * G := by linarith
  exact ⟨lt_of_mul_lt_mul_left hy (by linarith), hx⟩

/-- A single high-scoring target suffices. This result uses an arbitrary
positive budget and does not depend on how the price is constructed. -/
theorem high_score_violation (hn : 75 ≤ n) (hb : 0 < b)
    (p : SubmodPrice n b) {f : BooleanFunction n} (hf : width n * b ≤ 4 * p.value {f}) :
    ∃ (Z : Pool n) (X Y : BooleanFunction n),
      let ξ := p.realRank.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
      p.realRank.LocalIngleton ξ ∧ 10 * (b : ℝ) < ξ ∧
        (width n : ℝ) * b < 19000000 * n * ξ := by
  obtain ⟨Z, X, Y, hξ, ht⟩ := p.extremal_gap
  refine ⟨Z, X, Y, hξ, ?_⟩
  have hf' : (width n : ℝ) * b ≤ 4 * (p.value {f} : ℝ) := by exact_mod_cast hf
  apply gap_lower (by exact_mod_cast hn) (by exact_mod_cast hb) (by exact_mod_cast width_linear hn)
  exact hf'.trans (mul_le_mul_of_nonneg_left (ht f) (by norm_num))

/-- This applies to every price with the exceptional-set guarantee of
`Balance.near_sqrt`, and gives a maximum gap in real rank units. -/
theorem rare_low_scores_violation (hn : 75 ≤ n) (hb : 0 < b) (p : SubmodPrice n b)
    (h : (univ.filter fun f => 4 * p.value {f} < width n * b).card ≤ n + 2^(2^n / 2)) :
    ∃ (Z : Pool n) (X Y : BooleanFunction n),
      let ξ := p.realRank.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
      p.realRank.LocalIngleton ξ ∧ 10 * (b : ℝ) < ξ ∧
        (width n : ℝ) * b < 19000000 * n * ξ := by
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card
    (h.trans_lt (Balance.exceptional_lt (by omega)))
  exact high_score_violation hn hb p (f := f) (le_of_not_gt fun ht =>
    hf (mem_filter.mpr ⟨mem_univ _, ht⟩))

/-- A submodular price with near-square-root scores and a simultaneous,
quantitatively large violation of Ingleton on an AND and an OR sharing
exactly the same pair of inputs. -/
theorem near_sqrt_violation (hn : 75 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4 * p.value {f} < width n * budget n).card ≤ n + 2^(2^n / 2) ∧
      ∃ (Z : Pool n) (X Y : BooleanFunction n),
        let ξ := p.realRank.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
        p.realRank.LocalIngleton ξ ∧ 10 * (budget n : ℝ) < ξ ∧
          (width n : ℝ) * budget n < 19000000 * n * ξ := by
  obtain ⟨p, hp⟩ := Balance.near_sqrt (show 10 ≤ n by omega)
  exact ⟨p, hp, rare_low_scores_violation hn (Balance.budget_pos n) p hp⟩

/-- Version entirely in the common integer units of the construction. -/
theorem near_sqrt_excess (hn : 75 ≤ n) :
    ∃ p : SubmodPrice n (budget n),
      (univ.filter fun f => 4 * p.value {f} < width n * budget n).card ≤ n + 2^(2^n / 2) ∧
      ∃ (Z : Pool n) (X Y : BooleanFunction n),
        let d := p.excess (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
        10 * budget n < d ∧ width n * budget n < 19000000 * n * d := by
  obtain ⟨p, hp, Z, X, Y, _, ht, hu⟩ := near_sqrt_violation hn
  have he := p.gap_le_excess (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
  refine ⟨p, hp, Z, X, Y, ?_, ?_⟩
  · exact_mod_cast ht.trans_le he
  · exact_mod_cast hu.trans_le (mul_le_mul_of_nonneg_left he (by positivity))

end QGCT.LinearRank
