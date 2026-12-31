module

public import QGCT.Intersection.Stability

/-!
# Averaging the meet constraint on two independent extensions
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

variable {I : Type*} [Fintype I] [Nonempty I]
variable [FiniteDimensional 𝕜 H] {p : I → End 𝕜 H} {e : I → I → ℝ}

theorem paired_bound (hp : ∀ i, (p i).IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ) (he : ∀ i j, 0 ≤ e i j)
    (h : ∀ i j (x : H), ‖D x - p i (p j x)‖ ≤ (δ+2*e i j)*‖x‖) :
    (4*(1-δ) - δ^4)*tr D ≤
      (4-3*δ-2*δ^2)*tr (bary p * D) + cross D (bary p) (bary p) +
        8*(𝔼 i, 𝔼 j, e i j)*tr D := by
  have ha := Finset.expect_le_expect (s:=univ) fun i _ =>
    Finset.expect_le_expect (s:=univ) fun j _ =>
      test_trace (hp i) (hp j) hd hδ (he i j) (h i j)
  simp only [expect_sub_distrib,expect_add_distrib,← Finset.mul_expect,
    ← Finset.expect_mul,Fintype.expect_const] at ha
  have hb := through_ge hd (bary_symm (f:=p) (fun i => (hp i).isSymmetric)) (δ^2)
  rw [through_mean,bary_left,tr_bary] at hb
  rw [cross_mean,bary_left,tr_bary]
  linarith only [ha,hb]

theorem replace_bound {r : ℝ} (hr : 0 ≤ r) (hd : D.IsSymmetricProjection)
    (hm : M.IsSymmetric) (hs : S.IsSymmetric) (hδ : 0 ≤ δ) (hd' : δ ≤ 3/4) :
    r*((4-3*δ-2*δ^2)*tr (M*D) + cross D M M) ≤
      r*(4-3*δ-2*δ^2)*tr (S*D) + (r+1)*cross D S S + 2*tr D +
       (r+3*r^2)*tr ((M-S)*(M-S)) := by
  have hc : 0 ≤ 4-3*δ-2*δ^2 := by nlinarith
  have ht : 4-3*δ-2*δ^2 ≤ 4 := by nlinarith
  have hp := tr_perturb hd hm hs r
  have hu := mul_nonneg (sq_nonneg r) (tr_energy (hm.sub hs))
  have hq := (mul_le_mul_of_nonneg_left hp hc).trans
    (mul_le_mul_of_nonneg_right ht (add_nonneg (tr_nonneg hd) hu))
  linarith only [hq,cross_perturb hd hm hs hr]
end QGCT.Intersection
