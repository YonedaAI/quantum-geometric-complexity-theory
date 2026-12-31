module

public import QGCT.Restrictions.Activation

/-!
# A two-point correlation interval for the restriction channel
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

structure Rate (μ : Law (Axis r)) (t : ℝ) : Prop where
  dim : 0 < r
  nonneg : 0 ≤ t
  half : t ≤ 1/2
  low (z w : BitString r) : 1-2*t ≤ kernel μ z w
  high (z w : BitString r) : kernel μ z w ≤ 1
  away {z w : BitString r} (h : z ≠ w) : kernel μ z w ≤ 1-2*t/r

theorem rate {t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Rate (onAxes r hr ht ht') t := by
  have hh : (t/r) * r = t := div_mul_cancel₀ _ (by positivity)
  have hp : 0 ≤ t/r := by positivity
  refine ⟨hr,ht,ht',fun z w => ?_,fun z w => ?_,fun {z w} h => ?_⟩
  · rw [kernel_eq]
    linarith only [hh,mul_le_mul_of_nonneg_left (signed_corr z w).1 hp]
  · rw [kernel_eq]
    linarith only [hh,mul_le_mul_of_nonneg_left (signed_corr z w).2 hp]
  rw [kernel_eq,mul_div_assoc]
  linarith only [hh,mul_le_mul_of_nonneg_left (signed_off h) hp]

variable {μ : Law (Axis r)} {t : ℝ} {z w : BitString r} (h : Rate μ t)
include h

theorem Rate.pos (z w : BitString r) : 0 ≤ kernel μ z w := by linarith [h.low z w,h.half]

theorem Rate.power (d : ℕ) (z w : BitString r) :
    0 ≤ kernel μ z w ^ d ∧ kernel μ z w ^ d ≤ 1 :=
  ⟨pow_nonneg (h.pos z w) _,pow_le_one₀ (h.pos z w) (h.high z w)⟩

theorem Rate.near (d : ℕ) (z w : BitString r) :
    1 - kernel μ z w ^ d ≤ 2*d*t := by
  have hu := one_add_mul_le_pow (show -2 ≤ -2*t by linarith [h.half]) d
  have hv := pow_le_pow_left₀ (show 0 ≤ 1 + -2*t by linarith [h.half])
    (show 1 + -2*t ≤ kernel μ z w by linarith [h.low z w]) d
  linarith

theorem Rate.far {L : ℝ} (hd : L * r ≤ d * t) (he : z ≠ w) :
    L * kernel μ z w ^ d ≤ 1 := by
  have hl' := h.high z w
  have h₁ := one_add_mul_le_pow (show -2 ≤ 1-kernel μ z w by linarith) d
  have h₂ : kernel μ z w * (1+(1-kernel μ z w)) ≤ 1 := by nlinarith [sq_nonneg (kernel μ z w - 1)]
  have h₃ : L ≤ (d:ℝ)*(1-kernel μ z w) := by
    have hp : 0 < (r:ℝ) := by exact_mod_cast h.dim
    have hh : L ≤ (d:ℝ)*(2*t/r) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h.nonneg]
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [h.away he]) (Nat.cast_nonneg _))
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (show L ≤ (1+(1-kernel μ z w))^d by linarith)
    (h.power d z w).1).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (h.pos _ _) (by linarith)) h₂

end QGCT.Restrictions
