module

public import QGCT.Intersection.Conditional

/-!
# Disjoint events bound the interference in a common direction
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

theorem disjoint_inner (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hδ : 0 ≤ δ) (h : ∀ x : H, ‖P (Q x)‖ ≤ δ * ‖x‖) (w : H) :
    2 * RCLike.re (inner 𝕜 (P w) (Q w)) ≤ δ * (‖P w‖^2 + ‖Q w‖^2) := by
  have hu := h (Q w)
  rw [Angles.fixed hq (LinearMap.mem_range_self _ _)] at hu
  have he := (re_inner_le_norm (𝕜 := 𝕜) (P w) (P (Q w))).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [Angles.fixed_inner hp (LinearMap.mem_range_self _ _)] at he
  linarith only [he,mul_nonneg hδ (sq_nonneg (‖P w‖-‖Q w‖))]

variable [FiniteDimensional 𝕜 H]

theorem disjoint_trace (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (h : ∀ x : H, ‖P (Q x)‖ ≤ δ * ‖x‖) : tr (P*Q) ≤ δ^2*tr Q := by
  rw [tr_overlap hp hq,tr_norm hq,mul_sum]
  apply sum_le_sum
  intro i _
  let w := Q (stdOrthonormalBasis 𝕜 H i)
  have hu := pow_le_pow_left₀ (norm_nonneg _) (h w) 2
  rw [Angles.fixed hq (LinearMap.mem_range_self _ _),mul_pow] at hu
  exact hu

theorem disjoint_cross (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ) (h : ∀ x : H, ‖P (Q x)‖ ≤ δ * ‖x‖) :
    2*cross D P Q ≤ δ*(tr (P*D) + tr (Q*D)) := by
  rw [cross_eq hd hp.isSymmetric,tr_overlap hp hd,tr_overlap hq hd,← sum_add_distrib,
    mul_sum,mul_sum]
  exact sum_le_sum fun _ _ => disjoint_inner hp hq hδ h _

theorem cross_estimate (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (h : ∀ x : H, ‖P (Q x)‖ ≤ (δ+η)*‖x‖) :
    2*cross D P Q ≤ δ*(tr (P*D)+tr (Q*D)) + 2*η*tr D := by
  have hu := disjoint_cross hp hq hd (add_nonneg hδ hη) h
  linarith only [hu,mul_le_mul_of_nonneg_left (tr_overlap_le hp hd) hη,
    mul_le_mul_of_nonneg_left (tr_overlap_le hq hd) hη]

theorem mean_cross {I : Type*} [Fintype I] [Nonempty I] {p : I → End 𝕜 H} {e : I → I → ℝ}
    (hp : ∀ i, (p i).IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ) (he : ∀ i j, 0 ≤ e i j)
    (h : ∀ i j (x : H), ‖p i (p j x)‖ ≤ (δ+e i j)*‖x‖) :
    cross D (bary p) (bary p) ≤ δ*tr (bary p * D) + (𝔼 i, 𝔼 j, e i j)*tr D := by
  have ha := Finset.expect_le_expect (s:=univ) fun i _ =>
    Finset.expect_le_expect (s:=univ) fun j _ =>
      cross_estimate (hp i) (hp j) hd hδ (he i j) (h i j)
  simp only [expect_add_distrib,← Finset.mul_expect,← Finset.expect_mul,Fintype.expect_const] at ha
  rw [cross_mean,bary_left,tr_bary]
  linarith only [ha]
end QGCT.Intersection
