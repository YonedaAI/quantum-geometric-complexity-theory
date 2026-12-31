module

public import QGCT.TensorPricing.GraphRates

/-!
# Resolving a rank increment in a binary network

Rounding the price to whole bits can hide one additional dimension.
Pair a rank r matrix with an identity of rank at most 2r. The pairing
can be chosen from r alone to detect any positive rank increment,
without tensor powers of either input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace QGCT.TensorPricing

namespace Context

variable {r s q d : ℕ}

def bits (r q : ℕ) := Nat.clog 2 (r*q)

def place (r : ℕ) := 2^Nat.clog 2 (r^2)

def calibration (r : ℕ) := place r / r

theorem place_bounds (hr : 0 < r) : r^2 ≤ place r ∧ place r ≤ 2*r^2 := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
  · subst r
    norm_num [place]
  have hp := one_lt_pow₀ h (by decide : 2 ≠ 0)
  have hh := Nat.pow_pred_clog_lt_self 2 hp
  rw [place,← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hp),pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ hh.le

theorem calibration_bounds (hr : 0 < r) : r ≤ calibration r ∧ calibration r ≤ 2*r := by
  have hh := place_bounds hr
  refine ⟨(Nat.le_div_iff_mul_le hr).mpr (by simpa [sq] using hh.1),?_⟩
  apply Nat.le_of_mul_le_mul_right _ hr
  exact (Nat.div_mul_le_self _ _).trans (hh.2.trans_eq (by ring))

theorem cutoff (hr : 0 < r) (hs : r < s) :
    bits r (calibration r) < bits s (calibration r) := by
  have ha : bits r (calibration r) ≤ Nat.clog 2 (r^2) :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.mul_div_le _ _)
  apply ha.trans_lt
  rw [bits,Nat.lt_clog_iff_pow_lt (by decide)]
  have hb : place r < r * (calibration r + 1) := Nat.lt_mul_div_succ _ hr
  apply hb.trans_le
  have hh := (calibration_bounds hr).1
  nlinarith only [hh,Nat.mul_le_mul_right (calibration r) hs]

theorem bits_mono (h : r ≤ s) (q : ℕ) : bits r q ≤ bits s q :=
  Nat.clog_mono_right _ (Nat.mul_le_mul_right _ h)

theorem bits_scaled (hr : 0 < r) (hq : 0 < q) :
    bits (2*r) q = bits r q + 1 := by
  rw [bits,bits,mul_assoc]
  have hu := Nat.le_pow_clog (by decide : 1 < 2) (r*q)
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide),pow_succ']
    exact Nat.mul_le_mul_left 2 hu
  have hh := Nat.clog_pos (by decide : 1 < 2) (show 1 < 2*(r*q) by
    have := Nat.mul_pos hr hq
    omega)
  have hb := Nat.le_pow_clog (by decide : 1 < 2) (2*(r*q))
  generalize Nat.clog 2 (2 * (r*q)) = b at hb hh ⊢
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [pow_succ'] at hb
  exact Nat.succ_le_succ ((Nat.clog_le_iff_le_pow (by decide)).mpr
    (Nat.le_of_mul_le_mul_left hb (by decide : 0 < 2)))

end Context

end QGCT.TensorPricing
