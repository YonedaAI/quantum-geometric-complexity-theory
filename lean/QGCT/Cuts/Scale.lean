module

public import QGCT.Cuts.Trace
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One polynomial allowance for biased and affine probes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

open Filter Topology

def Gain (C : ℝ) := 1000 ≤ C ∧ ∀ t : ℕ, (t:ℝ)^3 ≤ C * (1001/1000:ℝ)^t

theorem gain : ∃ C : ℝ, Gain C := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 1001/1000)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1000+(N:ℝ)^3,le_add_of_nonneg_right (by positivity),?_⟩
  intro t
  have he := one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 1001/1000)
  rcases le_total t N with ht|ht
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.cast_le.mpr ht) 3).trans
      ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1000)).trans
      (le_mul_of_one_le_right (by positivity) he))
  have hh := (div_lt_one (by positivity : (0:ℝ) < (1001/1000:ℝ)^t)).mp (hN t ht)
  exact hh.le.trans (le_mul_of_one_le_left (by positivity)
    (by linarith [show 0 ≤ (N:ℝ)^3 by positivity]))

variable {C : ℝ} {t r m s : ℕ}

theorem Gain.pos (h : Gain C) : 0 < C := lt_of_lt_of_le (by norm_num) h.1

theorem rank_gain (h : 10*r + t ≤ 10*k) :
    (1001/1000:ℝ)^t * 2^r ≤ 2^k := by
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ (0:ℕ)) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm t,mul_comm k,mul_comm r,pow_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by norm_num : (1001/1000:ℝ)^10 ≤ 2) t)
    (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cell_gain (h : 2*t ≤ 7*s) (hs : s ≤ t) :
    (1001/1000:ℝ)^t ≤ (8/7:ℝ)^s * (20/21:ℝ)^(t-s) := by
  apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ (0:ℕ)) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm t,pow_mul]
  have ha : (1001/1000:ℝ)^7 ≤ (8/7:ℝ)^2 * (20/21:ℝ)^5 := by norm_num
  refine (pow_le_pow_left₀ (by positivity) ha t).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    (by positivity) (by positivity)

end QGCT.Cuts
