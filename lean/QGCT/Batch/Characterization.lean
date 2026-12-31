module

public import QGCT.Batch.Normalize
public import QGCT.Batch.Operational
public import QGCT.Batch.Limit

/-!
# Submodular prices are exactly amortized batch costs

A single target pool is fixed throughout. The score set uses every
positive integer denominator and the unrounded numerator of the price.
Its supremum is attained by an exact rational price. The infimum over
positive batch sizes agrees with the limit of the entire sequence.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open Cslib Filter Topology

variable {n b : ℕ}

/-- All rationally normalized prices of a target pool, as real numbers. -/
def scores (T : Pool n) : Set ℝ :=
  {r | ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, (p.value T : ℝ) / b = r}

def maximumPrice (T : Pool n) : ℝ := sSup (scores T)

theorem score_cast (p : SubmodPrice n b) (T : Pool n) :
    (score p T : ℝ) = (p.value T : ℝ) / b := by
  rw [score, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- Exact finite-batch inequality in integer units. -/
theorem price_le_batch (p : SubmodPrice n b) (hb : 0 < b) (T : Pool n) (N : ℕ) :
    N * p.value T ≤ batchCost T N * b := by
  have h := cost_lower (access n) (score_feasible p hb) T N
  rw [score_empty, sub_zero, score, ← mul_div_assoc,
    div_le_iff₀ (show (0 : ℚ) < b by exact_mod_cast hb)] at h
  rw [batchCost_eq]
  exact_mod_cast h

theorem price_le_rate (p : SubmodPrice n b) (hb : 0 < b) (T : Pool n) :
    (p.value T : ℝ) / b ≤ rate (rules n) ∅ T := by
  have h := feasible_rate_le (access n) (score_feasible p hb) T
  rw [score_empty, sub_zero, score_cast] at h
  exact h

/-- One exact rational price attains the infimum of the average batch costs. -/
theorem greatest_score (T : Pool n) : IsGreatest (scores T) (rate (rules n) ∅ T) := by
  obtain ⟨b, hb, p, hp⟩ := optimal_price T
  have he := hp.rate_eq (access n)
  rw [score_empty, sub_zero, score_cast] at he
  refine ⟨⟨b, hb, p, he.symm⟩, ?_⟩
  rintro _ ⟨d, hd, P, rfl⟩
  exact price_le_rate P hd T

theorem maximumPrice_eq_rate (T : Pool n) :
    maximumPrice T = rate (rules n) ∅ T :=
  (greatest_score T).csSup_eq

theorem maximumPrice_attained (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, (p.value T : ℝ) / b = maximumPrice T := by
  rw [maximumPrice_eq_rate]
  exact (greatest_score T).1

theorem price_le_maximum (p : SubmodPrice n b) (hb : 0 < b) (T : Pool n) :
    (p.value T : ℝ) / b ≤ maximumPrice T := by
  rw [maximumPrice_eq_rate]
  exact price_le_rate p hb T

/-- Exact operational characterization. The index `N + 1` runs through
every positive number of initial empty pools. -/
theorem price_eq_infimum (T : Pool n) :
    maximumPrice T = ⨅ N : ℕ, (batchCost T (N+1) : ℝ) / (↑(N+1) : ℝ) := by
  simp only [maximumPrice_eq_rate, rate, averageCost, batchCost_eq]

theorem singleton_price_eq_infimum (f : BooleanFunction n) :
    maximumPrice {f} = ⨅ N : ℕ, (batchCost {f} (N+1) : ℝ) / (↑(N+1) : ℝ) :=
  price_eq_infimum _

/-- The averages converge without passing to a subsequence. -/
theorem average_tendsto_price (T : Pool n) :
    Tendsto (fun N : ℕ => (batchCost T N : ℝ) / N) atTop (𝓝 (maximumPrice T)) := by
  obtain ⟨_, _, _, ht, _⟩ := finite_rate (access n) T
  simpa only [maximumPrice_eq_rate, batchCost_eq] using! ht

/-- Bound on the finite-size error. The overhead is independent of the
batch size and accounts for every filler pool. -/
theorem bounded_overhead (T : Pool n) :
    ∃ C : ℕ, ∀ N : ℕ, N * maximumPrice T ≤ (batchCost T N : ℝ) ∧
      (batchCost T N : ℝ) ≤ N * maximumPrice T + C := by
  obtain ⟨p, hp, he, _, C, hc⟩ := finite_rate (access n) T
  refine ⟨C, fun N => ?_⟩
  rw [maximumPrice_eq_rate, he, batchCost_eq]
  exact ⟨by exact_mod_cast cost_lower (access n) hp.feasible T N, by exact_mod_cast hc N⟩

/-- Simultaneous attaining price and reserve-restoring execution. The
match `k * p.value T = c * b` is an exact equality of natural numbers. -/
theorem exact_certificate (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, (p.value T : ℝ) / b = maximumPrice T ∧
      ∃ (Z : Multiset (Pool n)) (k c : ℕ), 0 < k ∧
        Run (rules n) (Z + k • {∅}) (Z + k • {T}) c ∧ k * p.value T = c * b := by
  obtain ⟨b, hb, p, hp⟩ := optimal_price T
  have he := hp.rate_eq (access n)
  rw [score_empty, sub_zero, score_cast] at he
  obtain ⟨Z, k, c, hk, hr, hu⟩ := hp.certificate
  refine ⟨b, hb, p, by rw [maximumPrice_eq_rate, he], Z, k, c, hk, hr, ?_⟩
  rw [score_empty, sub_zero, score, ← mul_div_assoc,
    div_eq_iff (show (b : ℚ) ≠ 0 from (Nat.cast_pos.mpr hb).ne')] at hu
  exact_mod_cast hu

end QGCT.Batch
