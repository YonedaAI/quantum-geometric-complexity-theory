module

public import QGCT.Intersection.Forms

/-!
# Dimension-free quadratic trace comparisons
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

variable [FiniteDimensional 𝕜 H]

theorem tr_single (hd : D.IsSymmetricProjection) (M : End 𝕜 H) :
    tr (M*D) = ∑ i, RCLike.re (inner 𝕜 (D (stdOrthonormalBasis 𝕜 H i))
                                       (M (D (stdOrthonormalBasis 𝕜 H i)))) := by
  have he : tr (D * (M*D)) = tr (M*D) := by
    rw [tr_comm D, mul_assoc, hd.isIdempotentElem.eq]
  rw [← he, tr_bilinear hd.isSymmetric]
  rfl

theorem through_le (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) :
    through D M M ≤ cross D M M := by
  rw [cross_sq hd hm, through_eq hd hm]
  refine sum_le_sum fun i _ => ?_
  let y := M (D (stdOrthonormalBasis 𝕜 H i))
  change RCLike.re (inner 𝕜 y (D y)) ≤ ‖y‖^2
  rw [inner_re_symm,ip_proj hd]
  exact pow_le_pow_left₀ (norm_nonneg _) (Angles.contract hd _) _

theorem cross_le (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) :
    cross D M M ≤ tr (M*M) := by
  have he : cross D M M = tr (M * (D * M)) := by
    rw [cross,tr_comm D, mul_assoc M (M * D) D,mul_assoc M D D,hd.isIdempotentElem.eq,
      ← mul_assoc, tr_comm (M*M),← mul_assoc,tr_comm (D*M)]
  rw [he,tr_bilinear hm,tr_sq hm]
  refine sum_le_sum fun i _ => ?_
  let y := M (stdOrthonormalBasis 𝕜 H i)
  change RCLike.re (inner 𝕜 y (D y)) ≤ ‖y‖^2
  rw [inner_re_symm,ip_proj hd]
  exact pow_le_pow_left₀ (norm_nonneg _) (Angles.contract hd _) _

omit [FiniteDimensional 𝕜 H] in
theorem square_tangent (x y : H) (a : ℝ) :
    2*a*RCLike.re (inner 𝕜 x y) - a^2 * ‖x‖^2 ≤ ‖y‖^2 := by
  have h := sq_nonneg ‖(a : 𝕜) • x - y‖
  rw [norm_sub_sq (𝕜 := 𝕜),inner_smul_real_left,norm_smul,RCLike.norm_ofReal,mul_pow,
    sq_abs] at h
  simp only [RCLike.real_smul_eq_coe_mul,RCLike.mul_re,RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero] at h
  linarith only [h]

theorem through_ge (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) (a : ℝ) :
    2*a*tr (M*D) - a^2*tr D ≤ through D M M := by
  rw [through_eq hd hm,tr_single hd,tr_norm hd,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  let w := D (stdOrthonormalBasis 𝕜 H i)
  have hw : w ∈ LinearMap.range D := LinearMap.mem_range_self _ _
  change 2*a*RCLike.re (inner 𝕜 w (M w)) - a^2*‖w‖^2 ≤ RCLike.re (inner 𝕜 (M w) (D (M w)))
  rw [inner_re_symm (M w), ip_proj hd]
  simpa only [Angles.fixed_inner hd hw] using square_tangent (𝕜:=𝕜) w (D (M w)) a
end QGCT.Intersection
