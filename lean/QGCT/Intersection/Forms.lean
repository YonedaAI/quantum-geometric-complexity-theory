module

public import QGCT.Intersection.Test

/-!
# Trace forms for two successive tests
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

def cross (D M S : End 𝕜 H) := tr (D * (M * (S * D)))

def through (D M S : End 𝕜 H) := tr (D * (M * (D * (S * D))))

theorem cross_mean {I : Type*} [Fintype I] (D : End 𝕜 H) (f : I → End 𝕜 H) :
    cross D (bary f) (bary f) = 𝔼 i, 𝔼 j, cross D (f i) (f j) := by
  unfold cross
  simp only [bary_left,bary_right,tr_bary]
  rw [expect_comm]

theorem through_mean {I : Type*} [Fintype I] (D : End 𝕜 H) (f : I → End 𝕜 H) :
    through D (bary f) (bary f) = 𝔼 i, 𝔼 j, through D (f i) (f j) := by
  unfold through
  simp only [bary_left,bary_right,tr_bary]
  rw [expect_comm]

variable [FiniteDimensional 𝕜 H]

theorem cross_eq (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) (S : End 𝕜 H) :
    cross D M S = ∑ i, RCLike.re (inner 𝕜 (M (D (stdOrthonormalBasis 𝕜 H i)))
                                        (S (D (stdOrthonormalBasis 𝕜 H i)))) := by
  rw [cross, tr_bilinear hd.isSymmetric]
  exact sum_congr rfl fun _ _ => congrArg RCLike.re (hm _ _).symm

theorem through_eq (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) (S : End 𝕜 H) :
    through D M S = ∑ i, RCLike.re (inner 𝕜 (M (D (stdOrthonormalBasis 𝕜 H i)))
                                          (D (S (D (stdOrthonormalBasis 𝕜 H i))))) := by
  rw [through, tr_bilinear hd.isSymmetric]
  exact sum_congr rfl fun _ _ => congrArg RCLike.re (hm _ _).symm

theorem cross_sq (hd : D.IsSymmetricProjection) (hm : M.IsSymmetric) :
    cross D M M = ∑ i, ‖M (D (stdOrthonormalBasis 𝕜 H i))‖^2 := by
  rw [cross_eq hd hm]
  simp only [inner_self_eq_norm_sq]

theorem test_trace (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ (δ+2*η)*‖x‖) :
    4*(1-δ)*tr D - (2-3*δ/2)*(tr (P*D) + tr (Q*D)) +
      through D P Q - cross D P Q ≤ 8*η*tr D := by
  rw [tr_norm hd, tr_overlap hp hd,tr_overlap hq hd,through_eq hd hp.isSymmetric,
    cross_eq hd hp.isSymmetric,← sum_add_distrib, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum fun _ _ =>
    test_bound hp hq hd (Angles.fixed hd (LinearMap.mem_range_self _ _)) hδ hη h
end QGCT.Intersection
