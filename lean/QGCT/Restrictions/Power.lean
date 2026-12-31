module

public import QGCT.Restrictions.Coincidence

/-!
# Converting quadratic discrepancies to repeated exact matches
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

theorem one_power {q v : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (he : 2*q = 1+v) (k : ℕ) :
    q^k ≤ (3/4:ℝ)^k + 4*v^2 := by
  rcases le_total q (3/4) with h|h
  · exact (pow_le_pow_left₀ hq h k).trans (le_add_of_nonneg_right (by positivity))
  have ht : 1/2 ≤ v := by linarith
  exact (pow_le_one₀ hq hu).trans ((by nlinarith : (1:ℝ) ≤ 4*v^2).trans
    (le_add_of_nonneg_left (by positivity)))

theorem two_power {q v w u : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (he : 4*q = 1+v+w+u)
    (k : ℕ) :
    q^k ≤ Real.exp 3 / 4^k + (k:ℝ)^2 * (v^2 + w^2 + u^2) := by
  by_cases ht : k*(v+w+u) ≤ 3
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [le_div_iff₀ (by positivity),← mul_pow]
    have hh : q*4 ≤ Real.exp (v+w+u) := by linarith [Real.add_one_le_exp (v+w+u)]
    refine (pow_le_pow_left₀ (by positivity) hh k).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr ht
  have hh : (3:ℝ)^2 ≤ (k*(v+w+u))^2 :=
    pow_le_pow_left₀ (by norm_num) (le_of_not_ge ht) _
  have hv : (v+w+u)^2 ≤ 3*(v^2+w^2+u^2) := by
    linarith [sq_nonneg (v-w),sq_nonneg (w-u),sq_nonneg (u-v)]
  have hk : 1 ≤ (k:ℝ)^2 * (v^2 + w^2 + u^2) := by
    rw [mul_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hv (sq_nonneg (k:ℝ))]
  exact (pow_le_one₀ hq hu).trans (hk.trans (le_add_of_nonneg_left (by positivity)))

theorem square_le (k : ℕ) : (k:ℝ)^2 ≤ (4:ℝ)^k := by
  have h : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul,mul_comm k,pow_mul] at hh
  norm_num at hh
  exact hh

end QGCT.Restrictions
