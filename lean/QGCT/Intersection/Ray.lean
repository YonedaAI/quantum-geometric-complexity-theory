module

public import QGCT.Contextual.Diagonal

/-!
# The extremal angle for three equicorrelated rays
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

def sharp : ℝ := Real.sqrt 3 - 1

theorem sharp_pos : 0 < sharp := by
  unfold sharp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem sharp_lt : sharp < 1 := by
  unfold sharp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem sharp_eq : sharp ^ 2 + 2 * sharp = 2 := by
  unfold sharp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem sharp_sq : 1 - sharp ^ 2 ≤ sharp ^ 2 := by
  have h : sharp ≤ 3/4 := by nlinarith [sharp_eq]
  linarith [sharp_eq]

def ray (u : H) : End ℝ H where
  toFun x := inner ℝ u x • u
  map_add' _ _ := by simp [inner_add_right, add_smul]
  map_smul' r x := by simp [inner_smul_right, mul_smul]

theorem ray_apply (u x : H) : ray u x = inner ℝ u x • u := rfl

theorem ray_proj (h : ‖u‖ = 1) : (ray u).IsSymmetricProjection := by
  constructor
  · change ray u * ray u = ray u
    ext x
    simp [ray_apply, h]
  · intro x y
    simp only [ray_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm x u]
    ring

theorem ray_sq (h : ‖u‖ = 1) (x : H) :
    ‖ray u x‖ ^ 2 = (inner ℝ u x) ^ 2 := by
  simp [ray_apply, norm_smul, h, Real.norm_eq_abs, sq_abs]

theorem bessel (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (x : H) :
    (inner ℝ w x - inner ℝ v w * inner ℝ v x)^2 ≤
      (1 - inner ℝ v w ^ 2) * (‖x‖ ^ 2 - inner ℝ v x ^ 2) := by
  have h := real_inner_mul_inner_self_le (w - ray v w) (x - ray v x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    eq_sub_of_add_eq (Angles.pythagoras (ray_proj hv) w), eq_sub_of_add_eq (Angles.pythagoras (ray_proj hv) x),
    ray_sq hv, ray_sq hv, hw] at h
  simp only [ray_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, real_inner_comm v w] at h
  linarith only [h]

theorem algebra (b c X : ℝ)
    (h : (c - sharp*b)^2 ≤ (1 - sharp^2)*(X - b^2)) :
    c^2 - 2*sharp^2*b*c + sharp^2*b^2 ≤ sharp^2 * X := by
  have hp := sharp_pos
  have ht : 0 < 1 - sharp ^ 2 := by nlinarith [sharp_lt]
  apply le_of_mul_le_mul_left _ ht
  have h₁ : (1 - sharp^2)*(sharp^2*X - (c^2 - 2*sharp^2*b*c + sharp^2*b^2)) =
      sharp^2*((1 - sharp^2)*(X-b^2) - (c-sharp*b)^2) +
        sharp^4*(b-c/2)^2 := by
    linear_combination (-sharp^2*b*c + (2+2*sharp-sharp^2)*c^2/4) * sharp_eq
  nlinarith only [h₁, mul_nonneg (sq_nonneg sharp) (sub_nonneg.mpr h),
    mul_nonneg (show 0 ≤ sharp^4 by positivity) (sq_nonneg (b-c/2))]

theorem triple (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = sharp) (huw : inner ℝ u w = sharp)
    (hvw : inner ℝ v w = sharp) (x : H) :
    ‖ray w x - ray u (ray v x)‖ ^ 2 ≤ sharp ^ 2 * ‖x‖ ^ 2 := by
  have h := bessel hv hw x
  rw [hvw] at h
  have ha := algebra _ _ _ h
  rw [norm_sub_sq_real, ray_sq hw, ray_sq hu]
  simp only [ray_apply, real_inner_smul_right, real_inner_smul_left,
    huv, real_inner_comm u w, huw]
  linarith only [ha]
end QGCT.Intersection
