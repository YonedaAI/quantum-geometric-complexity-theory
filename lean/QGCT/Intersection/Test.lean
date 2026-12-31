module

public import QGCT.Intersection.Average

/-!
# An amplitude test for a common intersection direction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

def testVec (P : End 𝕜 H) (w : H) := w+w-P w

theorem ip_proj (hp : P.IsSymmetricProjection) (w : H) :
    RCLike.re (inner 𝕜 (P w) w) = ‖P w‖^2 := by
  rw [← Angles.fixed_inner hp (LinearMap.mem_range_self P w) w, inner_self_eq_norm_sq]

theorem test_sq (hp : P.IsSymmetricProjection) (w : H) :
    ‖testVec P w‖^2 = 4 * ‖w‖^2 - 3 * ‖P w‖^2 := by
  rw [testVec,norm_sub_sq (𝕜 := 𝕜),norm_add_sq (𝕜 := 𝕜),inner_self_eq_norm_sq,
    inner_add_left,map_add,inner_re_symm w (P w),ip_proj hp]
  ring

theorem test_apply (hp : P.IsSymmetricProjection) (w : H) : P (testVec P w) = P w := by
  rw [testVec,map_sub,map_add,Angles.fixed hp (LinearMap.mem_range_self P w),add_sub_cancel_right]

theorem test_value (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w) :
    RCLike.re (inner 𝕜 (testVec P w) (D (testVec Q w) - P (Q (testVec Q w)))) =
      4 * ‖w‖^2 - 2 * (‖P w‖^2 + ‖Q w‖^2) +
        RCLike.re (inner 𝕜 (P w) (D (Q w))) - RCLike.re (inner 𝕜 (P w) (Q w)) := by
  have h : inner 𝕜 w (D (Q w)) = inner 𝕜 w (Q w) := by rw [← hd.isSymmetric, hw]
  rw [inner_sub_right, ← hp.isSymmetric, test_apply hp, test_apply hq]
  simp only [testVec,map_sub,map_add,hw,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,h,inner_self_eq_norm_sq,inner_re_symm w (Q w),ip_proj hp,ip_proj hq]
  ring

theorem test_bound (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ (δ + 2*η) * ‖x‖) :
    4*(1-δ)*‖w‖^2 - (2-3*δ/2)*(‖P w‖^2+‖Q w‖^2) +
      RCLike.re (inner 𝕜 (P w) (D (Q w))) - RCLike.re (inner 𝕜 (P w) (Q w))
        ≤ 8*η*‖w‖^2 := by
  have ha := (re_inner_le_norm (𝕜 := 𝕜) (testVec P w)
    (D (testVec Q w) - P (Q (testVec Q w)))).trans
      (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  rw [test_value hp hq hd hw] at ha
  have hb := mul_nonneg (show 0 ≤ δ+2*η by positivity)
    (sq_nonneg (‖testVec P w‖ - ‖testVec Q w‖))
  rw [sub_sq,test_sq hp,test_sq hq] at hb
  linarith only [ha,hb,mul_nonneg hη (sq_nonneg ‖P w‖),mul_nonneg hη (sq_nonneg ‖Q w‖)]
end QGCT.Intersection
