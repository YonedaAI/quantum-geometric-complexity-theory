module

public import QGCT.Intersection.Residual
public import QGCT.Intersection.EnergyIdentity

/-!
# A quadratic inequality for a triple of coarse measurements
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

theorem slack_symm (hd : D.IsSymmetricProjection) (P Q : End 𝕜 H) (w : H) :
    slack P Q D w = slack Q P D w := by
  have he : RCLike.re (inner 𝕜 (P w) (D (Q w))) =
      RCLike.re (inner 𝕜 (Q w) (D (P w))) := by
    rw [← hd.isSymmetric,inner_re_symm]
  unfold slack
  rw [he,inner_re_symm (P w) (Q w),add_comm (‖P w‖^2)]

theorem point_test (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ sharp*‖x‖)
    (h' : ∀ x : H, ‖D x - Q (P x)‖ ≤ sharp*‖x‖) :
    2*(sharp^2*(‖P w‖^2+‖Q w‖^2)-sharp^4*‖w‖^2 -
      RCLike.re (inner 𝕜 (P w) (D (Q w)))) + 4*sharp*slack P Q D w ≤
        ‖part P Q D w‖^2 + ‖part Q P D w‖^2 := by
  have hr := dev_test hq hp hd hw h'
  rw [slack_symm hd] at hr
  linarith only [dev_pair hp hq hd hw, dev_test hp hq hd hw h, hr]

def costSlack (P Q D : End 𝕜 H) :=
  4*(1-sharp)*tr D - (2-3*sharp/2)*(tr (P*D)+tr (Q*D)) + through D P Q - cross D P Q

variable [FiniteDimensional 𝕜 H]

theorem slack_trace (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) :
    costSlack P Q D = ∑ i, slack P Q D (D (stdOrthonormalBasis 𝕜 H i)) := by
  rw [costSlack,tr_norm hd,tr_overlap hp hd,tr_overlap hq hd,through_eq hd hp.isSymmetric,
    cross_eq hd hp.isSymmetric]
  simp only [slack,sum_add_distrib,sum_sub_distrib,← mul_sum]

theorem compression (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ sharp*‖x‖)
    (h' : ∀ x : H, ‖D x - Q (P x)‖ ≤ sharp*‖x‖) :
    sharp^2*(tr (P*D)+tr (Q*D)) - sharp^4*tr D - through D P Q +
      2*sharp*costSlack P Q D ≤ hs2 (part P Q D) := by
  have he : 2*(sharp^2*(tr (P*D)+tr (Q*D)) - sharp^4*tr D - through D P Q) +
      4*sharp*costSlack P Q D ≤ hs2 (part P Q D * D) + hs2 (part Q P D * D) := by
    rw [slack_trace hp hq hd,tr_norm hd,tr_overlap hp hd,tr_overlap hq hd,
      through_eq hd hp.isSymmetric,hs2,hs2,← sum_add_distrib,← sum_add_distrib,
      mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ =>
      point_test hp hq hd (Angles.fixed hd (LinearMap.mem_range_self _ _)) h h'
  have ht := hs2_cap hd (part_flip hq hp hd)
  rw [hs2_flip (part_flip hq hp hd)] at ht
  linarith only [he,ht,hs2_cap hd (part_flip hp hq hd)]
end QGCT.Intersection
