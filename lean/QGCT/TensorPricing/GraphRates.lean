module

public import QGCT.TensorPricing.GraphPower

/-!
# Amortized whole-bit prices

When a network realizes independent copies jointly, the whole-bit cost
per copy converges to the logarithmic price. At positive separation the
infimum is attained for a finite number of copies exactly for rank zero
or a power of two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace QGCT.TensorPricing

theorem bits_strict {d e : ℕ} (hd : 0 < d) (h : d < e) : bits d < bits e :=
  div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num))

theorem bits_le_clog (d : ℕ) : bits d ≤ Nat.clog 2 d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [bits]
  simpa using bits_mono hd (Nat.le_pow_clog (by decide : 1 < 2) d)

theorem clog_lt_bits_add_one (d : ℕ) : (Nat.clog 2 d : ℝ) < bits d + 1 := by
  by_cases hd : 1 < d
  · have hn := Nat.clog_pos (by decide : 1 < 2) hd
    have ht := bits_strict (by positivity) (Nat.pow_pred_clog_lt_self 2 hd)
    rw [bits_pow, bits_two, mul_one, Nat.pred_eq_sub_one, Nat.cast_pred hn] at ht
    linarith
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [bits]

theorem bits_eq_clog_iff (d : ℕ) :
    bits d = Nat.clog 2 d ↔ d = 0 ∨ ∃ k : ℕ, d = 2 ^ k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact Or.inl hd
    refine Or.inr ⟨Nat.clog 2 d, ?_⟩
    rcases (Nat.le_pow_clog (by decide : 1 < 2) d).eq_or_lt with he | he
    · exact he
    · have hl := bits_strict hd he
      rw [bits_pow, bits_two, mul_one, h] at hl
      exact (lt_irrefl _ hl).elim
  · rintro (rfl | ⟨k,rfl⟩)
    · simp [bits]
    · rw [bits_pow, bits_two, mul_one, Nat.clog_pow _ _ (by decide)]

variable {P X Y K : Type*} [PseudoMetricSpace P] [Field K]

/-- Minimum whole-bit price per copy in a batch of size `n > 0`. -/
def binaryRate (a b : P) [Fintype Y] (M : Matrix X Y K) (n : ℕ) : ℝ :=
  dist a b * Nat.clog 2 (M.rank ^ n) / n

variable [Fintype Y]

theorem binaryRate_bounds (a b : P) (M : Matrix X Y K) {n : ℕ} (hn : 0 < n) :
    twoSitePrice a b M ≤ binaryRate a b M n ∧
    binaryRate a b M n ≤ twoSitePrice a b M + dist a b / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := mul_le_mul_of_nonneg_left (bits_le_clog (M.rank ^ n))
    (dist_nonneg (x := a) (y := b))
  have hu := mul_le_mul_of_nonneg_left (clog_lt_bits_add_one (M.rank ^ n)).le
    (dist_nonneg (x := a) (y := b))
  rw [bits_pow, mul_comm (n : ℝ), ← mul_assoc] at hl
  rw [bits_pow, mul_add, mul_one, mul_comm (n : ℝ), ← mul_assoc] at hu
  unfold binaryRate twoSitePrice
  rw [le_div_iff₀ hp, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact ⟨hl, hu⟩

theorem binaryRate_tendsto (a b : P) (M : Matrix X Y K) :
    Tendsto (binaryRate a b M) atTop (𝓝 (twoSitePrice a b M)) := by
  have hu := (tendsto_const_nhds (x := twoSitePrice a b M)).add
    (tendsto_const_div_atTop_nhds_zero_nat (dist a b))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (binaryRate_bounds a b M hn).1
  · exact (eventually_gt_atTop 0).mono fun n hn => (binaryRate_bounds a b M hn).2

theorem binaryRate_eq_iff (a b : P) (hab : 0 < dist a b) (M : Matrix X Y K)
    {n : ℕ} (hn : 0 < n) :
    binaryRate a b M n = twoSitePrice a b M ↔
      M.rank = 0 ∨ ∃ k : ℕ, M.rank = 2 ^ k := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [binaryRate, twoSitePrice, div_eq_iff hp.ne', mul_assoc, mul_comm (bits M.rank),
    ← bits_pow, mul_right_inj' hab.ne', eq_comm, bits_eq_clog_iff]
  constructor
  · rintro (hz | ⟨k,hk⟩)
    · exact Or.inl (by_contra fun h => pow_ne_zero _ h hz)
    have hd : M.rank ∣ 2 ^ k := hk ▸ dvd_pow_self M.rank hn.ne'
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact Or.inr ⟨j,hj⟩
  · rintro (hz | ⟨k,hk⟩)
    · exact Or.inl (by rw [hz, zero_pow hn.ne'])
    exact Or.inr ⟨k * n, by rw [hk, pow_mul]⟩

variable [Fintype X]

/-- Rates attainable by actual finite networks, with arbitrary positive
batch size and arbitrary power-of-two edge alphabets. -/
def binaryNetworkRates (a b : P) (M : Matrix X Y K) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ q ∈ binaryNetworkPrices a b (matrixCopies M n), r = q / n}

theorem binaryRate_mem (a b : P) (M : Matrix X Y K) {n : ℕ} (hn : 0 < n) :
    binaryRate a b M n ∈ binaryNetworkRates a b M :=
  ⟨n, hn, _, (optimal_binaryNetworkPrice_copies a b M n).1, rfl⟩

theorem binaryRate_le (a b : P) (M : Matrix X Y K) {n : ℕ} {q : ℝ}
    (hq : q ∈ binaryNetworkPrices a b (matrixCopies M n)) :
    binaryRate a b M n ≤ q / n :=
  div_le_div_of_nonneg_right ((optimal_binaryNetworkPrice_copies a b M n).2 hq)
    (Nat.cast_nonneg _)

/-- The greatest lower bound over all binary networks at all batch sizes. -/
theorem isGLB_binaryNetworkRates (a b : P) (M : Matrix X Y K) :
    IsGLB (binaryNetworkRates a b M) (twoSitePrice a b M) := by
  constructor
  · rintro _ ⟨n,hn,q,hq,rfl⟩
    exact (binaryRate_bounds a b M hn).1.trans (binaryRate_le a b M hq)
  · intro r hr
    exact ge_of_tendsto (binaryRate_tendsto a b M)
      ((eventually_gt_atTop 0).mono fun n hn => hr (binaryRate_mem a b M hn))

/-- At distinct sites a finite batch attains the infimum precisely for
a zero matrix or power-of-two rank. -/
theorem binaryNetworkRates_attainment_iff (a b : P) (hab : 0 < dist a b)
    (M : Matrix X Y K) :
    twoSitePrice a b M ∈ binaryNetworkRates a b M ↔
      M.rank = 0 ∨ ∃ k : ℕ, M.rank = 2 ^ k := by
  constructor
  · rintro ⟨n,hn,q,hq,he⟩
    exact (binaryRate_eq_iff a b hab M hn).mp
      (((binaryRate_le a b M hq).trans_eq he.symm).antisymm (binaryRate_bounds a b M hn).1)
  · intro hr
    rw [← (binaryRate_eq_iff a b hab M Nat.one_pos).mpr hr]
    exact binaryRate_mem a b M Nat.one_pos

end QGCT.TensorPricing
