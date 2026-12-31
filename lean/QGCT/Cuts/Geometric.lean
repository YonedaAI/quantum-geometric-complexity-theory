module

public import QGCT.Cuts.Budget

/-!
# Summable losses after accounting for all gates and conditioning
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {i t : ℕ} {C : ℝ}

theorem square_cost (hC : Gain C) (t : ℕ) : (t:ℝ)^2 ≤ C*2^t := by
  have ht : (t:ℝ)^2 ≤ (t:ℝ)^3 := by
    by_cases h : t = 0
    · simp [h]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by decide)
  exact ht.trans ((hC.2 _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) t) hC.pos.le))

theorem allow (hC : Gain C) (hs : i+t = k) :
    allowance C k i t ≤ 1803 * C * (i+1:ℝ) * 2^(k+t) := by
  have hc := hC.pos
  have ht : (2:ℝ)^(t+1) * (tries i:ℝ) = 2^k*(2*((i:ℝ)+1)) := by
    rw [tries,← hs,pow_add,pow_succ]
    push_cast
    ring
  have hh : 1 ≤ (2:ℝ)^k * ((i:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simp)
  have hv : 1 + (2:ℝ)^(t+1) * (tries i:ℝ) ≤ 3*(2:ℝ)^k*((i:ℝ)+1) := by
    rw [ht]
    linarith
  have hu := mul_le_mul (square_cost hC t) hv (by positivity) (by positivity)
  rw [allowance,pow_add (2:ℝ) k t]
  linarith only [hu,show 0 ≤ C * (i:ℝ) * 2^k * 2^t by positivity]

def term (i : ℕ) : ℝ := ((i:ℝ)+1)^4 / 2^i

theorem sum_stage (hC : Gain C) (hi : i < k) (ht : k-i = t)
    {z : ℝ} (h : (t:ℝ)^2 * z ≤ (4*i+2:ℝ)*allowance C k i t) :
    (k:ℝ)^2 * z ≤ 7212*C*4^k * term i := by
  have hc := hC.pos
  have hs : i+t = k := by omega
  by_cases hz : 0 ≤ z
  · have hu : k ≤ (i+1)*t := by
      have hx := Nat.mul_le_mul_left i (show 1 ≤ t by omega)
      nlinarith
    have ha : (k:ℝ)^2 ≤ ((i:ℝ)+1)^2 * (t:ℝ)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
    have hl := h.trans (mul_le_mul (show 4*i+2 ≤ 4*((i:ℝ)+1) by linarith)
      (allow hC hs) (by unfold allowance; positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_right ha hz).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
    have he : (2:ℝ)^(k+t) * 2^i = 4^k := by
      rw [← pow_add,show k+t+i=2*k by omega,pow_mul]
      norm_num
    unfold term
    rw [← he]
    apply le_of_eq
    field_simp
    ring
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hz)).trans
    (by unfold term; positivity)

end QGCT.Cuts
