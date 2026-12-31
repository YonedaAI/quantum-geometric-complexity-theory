module

public import QGCT.Masking.Subcritical
public import QGCT.Moments.Probe

/-!
# The exact asymptotic scale of the marking order

An arbitrary order function may oscillate. A uniform polynomial bound on
the available table length is exactly a lower big-Omega bound of width
over log width on this order. This already provides a polynomial margin
parameter for the reconstruction theorem at the largest even order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

/-- The longest hidden truth table that fits has polynomial length. -/
def Scale (k : ℕ → ℕ) : Prop :=
  PolynomiallyBounded (fun n => 2 ^ (n / (k n + 1)))

theorem power_domination (d : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ d < 2 ^ n := by
  apply (growth_iff_log id id tendsto_id).mpr _ d
  intro r
  have h : (fun _ : ℕ => ((0 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n) := by
    simp
  simpa using logarithmic_fit_of_littleO (fun _ => 0) h r

/-- Passing from arbitrary order to its largest even suborder only
costs a constant factor in the exponent of the margin bound. -/
theorem Scale.resolves {k : ℕ → ℕ} (hk : Scale k) :
    ∃ d : ℕ, ∀ᶠ n in atTop, Resolves n (n^d) (k n / 2) := by
  obtain ⟨d,hd⟩ := hk
  refine ⟨(d+1)*2, ?_⟩
  filter_upwards [hd, power_domination ((d+1)*2), eventually_ge_atTop 2] with n hn hp h2
  have hu : 2^(n+1) ≤ n^((d+1)*(k n+1)) := by
    calc
      _ ≤ 2^((n / (k n+1)+1)*(k n+1)) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
      _ ≤ _ := by
        rw [pow_mul,pow_mul,pow_succ 2,pow_succ n d]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul hn h2) _
  have hb : 2 ≤ k n := by
    by_contra! hx
    have hq : 2^n ≤ n^((d+1)*2) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans
        (hu.trans (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ (by omega))))
    exact hp.not_ge hq
  rw [Resolves, ← pow_mul, Nat.mul_assoc]
  exact hu.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))

/-- The floor in the word count and parity rounding in reconstruction
leave no gap in the criterion, even for nonmonotone orders. -/
theorem scale_iff_bigO (k : ℕ → ℕ) :
    Scale k ↔ (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (k n : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hk
    obtain ⟨d,hd⟩ := hk.resolves
    apply IsBigO.of_bound ((d : ℝ)/Real.log 2)
    filter_upwards [hd, eventually_ge_atTop 2] with n hn h2
    have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp := Real.log_pos hx
    have hpow : (2 : ℝ) ^ (n+1) ≤ ((n : ℝ)^d) ^ (2*(k n / 2)) := by
      unfold Resolves at hn
      exact_mod_cast hn
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow, Real.log_pow] at hh
    have hu : ((2*(k n / 2) : ℕ) : ℝ) ≤ (k n : ℝ) := by exact_mod_cast Nat.mul_div_le (k n) 2
    simp only [Real.norm_natCast,Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
    rw [div_le_iff₀ hp, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl]
    calc
      _ ≤ ((n+1 : ℕ) : ℝ) * Real.log 2 := by gcongr; omega
      _ ≤ _ := hh
      _ ≤ (k n : ℝ) * ((d : ℝ)*Real.log n) := by gcongr
      _ = _ := by ring
  · intro hk
    obtain ⟨c,hc,hb⟩ := hk.exists_pos
    obtain ⟨d,hd⟩ := exists_nat_gt (c * Real.log 2)
    refine ⟨d, ?_⟩
    filter_upwards [hb.bound, eventually_ge_atTop 2] with n hn h2
    have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp := Real.log_pos hx
    simp only [Real.norm_natCast,Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le),
      div_le_iff₀ hp] at hn
    have hf : ((n / (k n+1) : ℕ) : ℝ) * ((k n : ℝ)+1) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n (k n + 1)
    have h : ((n / (k n+1) : ℕ) : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log n := by
      apply le_of_mul_le_mul_right _ (show 0 < (k n : ℝ)+1 by positivity)
      calc
        _ = (((n / (k n+1) : ℕ) : ℝ) * ((k n : ℝ)+1)) * Real.log 2 := by ring
        _ ≤ (c * k n * Real.log n) * Real.log 2 := mul_le_mul_of_nonneg_right (hf.trans hn) hl.le
        _ = (c * Real.log 2) * Real.log n * k n := by ring
        _ ≤ (d : ℝ) * Real.log n * ((k n : ℝ)+1) := by gcongr; linarith
    have hpow : (2 : ℝ) ^ (n / (k n + 1)) ≤ (n : ℝ)^d := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      exact h
    exact_mod_cast hpow

end QGCT.Masking
