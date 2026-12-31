module

public import QGCT.Masking.QueryRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Quantitative estimates on rotation angles

Write θ(p)=2 arcsin √p. If q ≤ p/2 then θ(p)−θ(q) is at least
θ(p)/8. For short evolutions, the gap in return probabilities grows
quadratically in the number of rotations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

open Real

variable {p q x y : ℝ}

def angle (p : ℝ) := 2 * arcsin (√p)

theorem angle_nonneg (p : ℝ) : 0 ≤ angle p :=
  mul_nonneg (by norm_num) (arcsin_nonneg.mpr (sqrt_nonneg p))

theorem angle_le_pi (p : ℝ) : angle p ≤ π := by
  unfold angle
  linarith only [arcsin_le_pi_div_two (√p)]

theorem sine_value (hp : p ≤ 1) : sin (arcsin (√p)) = √p :=
  sin_arcsin ((by norm_num : (-1:ℝ) ≤ 0).trans (sqrt_nonneg _))
    (by simpa using sqrt_le_sqrt hp)

theorem cos_angle (hp : 0 ≤ p) (hp' : p ≤ 1) : cos (angle p) = 1-2*p := by
  rw [angle,cos_two_mul_eq_one_sub,sine_value hp',sq_sqrt hp]

theorem sine_lower (hx : 0 ≤ x) (hx' : x ≤ π/2) : x/2 ≤ sin x := by
  have hh : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_le_four])
  exact (show x/2 = (1:ℝ)/2*x by ring).le.trans
    ((mul_le_mul_of_nonneg_right hh hx).trans (mul_le_sin hx hx'))

theorem angle_bounds (hp : p ≤ 1) : 2*√p ≤ angle p ∧ angle p ≤ 4*√p := by
  have hx := arcsin_nonneg.mpr (sqrt_nonneg p)
  have hl := sin_le hx
  have hr := sine_lower hx (arcsin_le_pi_div_two _)
  rw [sine_value hp] at hl hr
  unfold angle
  constructor <;> linarith

theorem angle_gap (hq : 0 ≤ q) (hp : p ≤ 1) (hh : 2*q ≤ p) :
    angle p / 8 ≤ angle p - angle q := by
  have hp' : 0 ≤ p := by linarith
  have hq' : q ≤ 1 := by linarith
  have hs : √q ≤ 3/4 * √p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp',sq_sqrt hq]
    linarith
  have hm := arcsin_le_arcsin (sqrt_le_sqrt (by linarith : q ≤ p))
  have ha := abs_sin_sub_sin_le (arcsin (√p)) (arcsin (√q))
  rw [abs_of_nonneg (sub_nonneg.mpr hm),sine_value hp,sine_value hq'] at ha
  have hl := (le_abs_self _).trans ha
  have hu := (angle_bounds hp).2
  unfold angle at *
  linarith

theorem cos_difference (x y : ℝ) :
    cos y ^ 2 - cos x ^ 2 = sin (x+y) * sin (x-y) := by
  rw [sin_add,sin_sub]
  linear_combination cos x ^ 2 * sin_sq_add_cos_sq y - cos y ^ 2 * sin_sq_add_cos_sq x

theorem short_gap {l : ℕ} (hq : 0 ≤ q) (hp : p ≤ 1) (hh : 2*q ≤ p)
    (hl : l * angle p ≤ 1/2) :
    (l:ℝ)^2*p/8 ≤ cos (l*angle q) ^ 2 - cos (l*angle p) ^ 2 := by
  have h₁ : l*angle p/8 ≤ l*angle p - l*angle q := by
    linarith only [mul_le_mul_of_nonneg_left (angle_gap hq hp hh) (Nat.cast_nonneg l)]
  have h₂ : 0 ≤ l*angle q := mul_nonneg (Nat.cast_nonneg _) (angle_nonneg q)
  have h₃ : 0 ≤ l*angle p := mul_nonneg (Nat.cast_nonneg _) (angle_nonneg p)
  have ha := sine_lower (show 0 ≤ l*angle p + l*angle q by linarith)
    (by linarith [two_le_pi])
  have hb := sine_lower (show 0 ≤ l*angle p - l*angle q by linarith)
    (by linarith [two_le_pi])
  rw [cos_difference]
  have hc : 2*(l:ℝ)*√p ≤ l*angle p := by
    linarith only [mul_le_mul_of_nonneg_left (angle_bounds hp).1 (Nat.cast_nonneg l)]
  have hp' : 0 ≤ p := by linarith
  calc
    _ = ((l:ℝ)*√p) * ((l:ℝ)*√p/8) := by
      rw [show l^2*p/8 = (l:ℝ)^2 * (√p)^2/8 by rw [sq_sqrt hp']]
      ring
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

end Coherent

end QGCT.Masking
