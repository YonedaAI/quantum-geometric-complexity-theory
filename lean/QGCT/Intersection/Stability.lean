module

public import QGCT.Intersection.Quadratic

/-!
# Cost of replacing a conditional mean by the unconditional mean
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

include 𝕜 in
theorem norm_perturb (x y : H) (r : ℝ) :
    r * ‖x‖^2 ≤ (r+1)*‖y‖^2+(r+r^2)*‖x-y‖^2 := by
  have he := square_tangent (𝕜 := 𝕜) (x-y) y r
  rw [inner_sub_left,map_sub,inner_self_eq_norm_sq,norm_sub_sq (𝕜:=𝕜)] at he
  rw [norm_sub_sq (𝕜:=𝕜)]
  linarith only [he]

variable [FiniteDimensional 𝕜 H]

theorem cross_perturb (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric)
    (hs : S.IsSymmetric) {r : ℝ} (hr : 0 ≤ r) :
    r * cross D M M ≤ (r+1)*cross D S S+(r+r^2)*tr ((M-S)*(M-S)) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cross_le hd (hm.sub hs)) (by positivity : 0 ≤ r+r^2)))
  rw [cross_sq hd hm,cross_sq hd hs,cross_sq hd (hm.sub hs),mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_perturb (𝕜 := 𝕜) _ _ r

theorem tr_perturb (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric)
    (hs : S.IsSymmetric) (r : ℝ) :
    2*r*(tr (M*D)-tr (S*D)) ≤ tr D + r^2 * tr ((M-S)*(M-S)) := by
  rw [← tr_sub,← sub_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cross_le hd (hm.sub hs)) (sq_nonneg r)))
  rw [tr_single hd,tr_norm hd,cross_sq hd (hm.sub hs),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let w := D (stdOrthonormalBasis 𝕜 H i)
  have he := square_tangent (𝕜:=𝕜) ((M-S) w) w r
  rw [inner_re_symm] at he
  exact (sub_le_iff_le_add.mp he)
end QGCT.Intersection
