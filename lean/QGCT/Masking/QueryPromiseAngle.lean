module

public import QGCT.Masking.QueryAmplification

/-!
# A two-branch measurement with an exact zero and uniform success

Tune one branch to cancel the target probability against the idle
branch. All sufficiently smaller probabilities survive the same test.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Real

namespace Coherent

variable {x p q : ℝ} {l : ℕ}

theorem half_turn (hx : 0 < x) (hx' : x ≤ π) :
    ∃ l : ℕ, π/2 ≤ l*x ∧ l*x ≤ π := by
  rcases le_total (π/2) x with h|h
  · exact ⟨1,by simpa,by simpa⟩
  let l := ⌈(π/2)/x⌉₊
  refine ⟨l,(div_le_iff₀ hx).mp (Nat.le_ceil _),?_⟩
  have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : (0:ℝ) ≤ (π/2)/x)) hx
  rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at hh
  exact hh.le.trans (by linarith only [h])

theorem small_angle (hq : 0 ≤ q) (hp : p ≤ 1) (hh : 256*q ≤ p) :
    8 * angle q ≤ angle p := by
  have hp' : 0 ≤ p := by linarith
  have hs : 16 * √q ≤ √p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp',sq_sqrt hq]
    linarith only [hh]
  linarith only [hs,(angle_bounds hp).1,(angle_bounds (show q ≤ 1 by linarith)).2]

theorem survives (hq : 0 ≤ q) (hp : p ≤ 1) (hh : 256*q ≤ p)
    (hl : l * angle p ≤ π) :
    √3 / 2 ≤ cos (l * angle q) := by
  have hu : l * angle q ≤ π/6 := by
    linarith only [hl,mul_le_mul_of_nonneg_left (small_angle hq hp hh)
      (Nat.cast_nonneg l),pi_pos]
  rw [← cos_pi_div_six]
  exact cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg (Nat.cast_nonneg _) (angle_nonneg q)) (by linarith [pi_pos]) hu

theorem one_coin (h : cos x ≤ 0) :
    ∃ w : Bool → ℝ, ∑ i, w i ^ 2 = 1 ∧ w true ^ 2 * cos x + w false ^ 2 = 0 := by
  have hd : 0 < 1-cos x := by linarith
  have ha : 0 ≤ 1/(1-cos x) := div_nonneg zero_le_one hd.le
  have hb : 0 ≤ -cos x/(1-cos x) := div_nonneg (neg_nonneg.mpr h) hd.le
  refine ⟨fun i => if i then √(1/(1-cos x)) else √(-cos x/(1-cos x)),?_⟩
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,sq_sqrt ha,sq_sqrt hb]
  constructor <;> field_simp <;> ring

theorem coin_power {w : Bool → ℝ} (hw : ∑ i, w i ^ 2 = 1)
    (hc : √3/2 ≤ cos x) : 3/4 ≤ (w true ^ 2 * cos x + w false ^ 2)^2 := by
  rw [Fintype.sum_bool] at hw
  have ha := mul_le_mul_of_nonneg_left (cos_le_one x) (sq_nonneg (w false))
  have hb : √3/2 ≤ w true ^ 2 * cos x + w false ^ 2 := by
    linarith only [hc,ha,congrArg (fun y => y * cos x) hw]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ √3/2) hb 2
  rwa [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3),show (2:ℝ)^2 = 4 by norm_num] at hh

end Coherent

end QGCT.Masking
