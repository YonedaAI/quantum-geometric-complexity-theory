module

public import QGCT.Intersection.Slack

/-!
# Paying for compression errors on an intersection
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

theorem dev_bound (hp : P.IsSymmetricProjection) (v e r : H) (hr : P r = r)
    (hi : r = P v + (sharp:𝕜) • (v+e)) : ‖v‖^2 ≤ ‖e‖^2 + ‖r‖^2 := by
  let y := v+e
  have hy : P y = y := by
    apply smul_right_injective H (by exact_mod_cast sharp_pos.ne' : (sharp:𝕜) ≠ 0)
    change r = P v + (sharp:𝕜) • y at hi
    change (sharp:𝕜) • P y = (sharp:𝕜) • y
    rw [← map_smul,← sub_eq_of_eq_add' hi,map_sub,hr,Angles.fixed hp (LinearMap.mem_range_self P v)]
  have hinner : RCLike.re (inner 𝕜 r y) =
      RCLike.re (inner 𝕜 v y) + sharp * ‖y‖^2 := by
    change r = P v + (sharp:𝕜) • y at hi
    rw [hi,inner_add_left,hp.isSymmetric,hy,map_add,inner_smul_real_left]
    simp only [RCLike.real_smul_eq_coe_mul,RCLike.mul_re,RCLike.ofReal_re,
      RCLike.ofReal_im, zero_mul, sub_zero,inner_self_eq_norm_sq]
  have he : e = y-v := by unfold y; abel
  have h := sq_nonneg ‖r-y‖
  rw [norm_sub_sq (𝕜:=𝕜),hinner] at h
  rw [he,norm_sub_sq (𝕜:=𝕜),inner_re_symm y v]
  linarith only [h,mul_nonneg sharp_pos.le (sq_nonneg ‖y‖)]

theorem dev_test (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ sharp * ‖x‖) :
    ‖dev D Q w‖^2 + 2*sharp*slack P Q D w ≤ ‖part P Q D w‖^2 := by
  have hr : P (part P Q D w) = part P Q D w := by
    rw [part_apply,map_sub,map_smul,Angles.fixed hp (LinearMap.mem_range_self _ _),
      Angles.fixed hp (LinearMap.mem_range_self _ _)]
  have hb := dev_bound hp _ _ _ hr (err_id hq hw)
  linarith only [hb,error_test hp hq hd hw h]

theorem dev_pair (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w) :
    2*(sharp^2*(‖P w‖^2+‖Q w‖^2)-sharp^4*‖w‖^2 -
      RCLike.re (inner 𝕜 (P w) (D (Q w)))) ≤ ‖dev D Q w‖^2 + ‖dev D P w‖^2 := by
  have h := sq_nonneg ‖dev D P w + dev D Q w‖
  rw [norm_add_sq (𝕜:=𝕜),dev,dev,inner_sub_left,inner_sub_right,inner_sub_right] at h
  rw [hd.isSymmetric (P w),Angles.fixed hd (LinearMap.mem_range_self _ _),
    inner_smul_real_left,inner_smul_real_right,inner_smul_real_left,
    inner_smul_real_right,← hd.isSymmetric w,hw,hd.isSymmetric (P w) w,hw] at h
  simp only [map_sub,RCLike.real_smul_eq_coe_mul,RCLike.mul_re,RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero,inner_self_eq_norm_sq,ip_proj hp,
    inner_re_symm w (Q w),ip_proj hq] at h
  unfold dev
  linarith only [h]
end QGCT.Intersection
