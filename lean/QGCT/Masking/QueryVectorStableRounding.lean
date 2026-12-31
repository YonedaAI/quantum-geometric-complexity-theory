module

public import QGCT.Masking.QueryVectorHalfLimit

/-!
# Rounding near the upper end of a power-of-two interval
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
namespace Fiber

variable {a c z d D m r : ℕ}

theorem clog_tight (hc : 0<c) : 2^Nat.clog 2 c < 2*c := by
  rcases eq_or_lt_of_le (show 1≤c from hc) with hc|hc
  · subst c
    norm_num
  have hh := Nat.pow_pred_clog_lt_self 2 hc
  nth_rw 1 [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1<2) hc)]
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left hh (by decide)

theorem clog_interval {x : ℕ} (h₁ : x ≤ 2^m) (h₂ : 2^m < 2*x) : Nat.clog 2 x = m := by
  apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr h₁)
  by_contra! hl
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (show Nat.clog 2 x + 1 ≤ m from hl)
  rw [pow_succ'] at hh
  exact h₂.not_ge ((Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) x)).trans hh)

theorem near_power (hz : z ≤ 2^m) (hc : 0<c)
    (hs : 2*(a:ℝ)*c*shortfall (2^(m+1)) z < 1) :
    (2:ℝ)^Nat.clog 2 c < 2*c*((z:ℝ)/(2:ℝ)^m)^a := by
  have he : shortfall (2^(m+1)) z = 1 - (z:ℝ)/(2:ℝ)^m := by
    rw [shortfall,pow_succ',Nat.cast_sub (Nat.mul_le_mul_left 2 hz)]
    push_cast
    field_simp
  have hr : (-2:ℝ) ≤ -shortfall (2^(m+1)) z := by
    rw [he]
    have hp : 0≤(z:ℝ)/(2:ℝ)^m := by positivity
    linarith
  have hu := one_add_mul_le_pow hr a
  rw [← sub_eq_add_neg,he,sub_sub_cancel] at hu
  have ht : (2:ℝ)^Nat.clog 2 c + 1 ≤ 2*c := by exact_mod_cast clog_tight hc
  rw [he] at hs
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2:ℝ)*c by positivity)
  linarith

theorem stable_clog (hz : z ≤ 2^m) (hc : 0<c)
    (hs : 2*(a:ℝ)*c*shortfall (2^(m+1)) z < 1) :
    Nat.clog 2 (z^a*c) = m*a + Nat.clog 2 c := by
  apply clog_interval
  · rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hz _) (Nat.le_pow_clog (by decide) _)
  have he := near_power hz hc hs
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)] at he
  have hu : (2:ℝ)^(m*a+Nat.clog 2 c) < 2*((z:ℝ)^a*c) := by
    rw [pow_add,pow_mul]
    linarith
  exact_mod_cast hu

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
