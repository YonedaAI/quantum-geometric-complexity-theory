module

public import QGCT.Intersection.Background
public import QGCT.Intersection.Quadratic

/-!
# A Gram estimate independent of the common background rank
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

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Background

theorem weight_sum (a : I → ℝ) (d : ℝ) :
    ∑ i, ∑ j, (if i = j then 1 else d)*(a i+a j) =
      2*(1+((Fintype.card I:ℝ)-1)*d)*(∑ i, a i) := by
  have he (i j : I) : (if i = j then 1 else d)*(a i+a j) =
      d*a i+d*a j+(if i = j then 2*(1-d)*a i else 0) := by
    by_cases h : i = j
    · subst j; simp; ring
    simp only [h,ite_false]; ring
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

omit [DecidableEq I] in
theorem inner_total (u : I → H) :
    ∑ i, ∑ j, 2*RCLike.re (inner 𝕜 (u i) (u j)) = 2*‖∑ i, u i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=𝕜),sum_inner]
  simp only [inner_sum,map_sum,Finset.mul_sum]

variable (f : I → End 𝕜 H)

theorem gram (hf : ∀ i, (f i).IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x : H, ‖D x - f i (f j x)‖ ≤ δ*‖x‖)
    {w : I → H} (hw : D (∑ i, f i (w i)) = 0) :
    ‖∑ i, f i (w i)‖^2 ≤ (1+((Fintype.card I:ℝ)-1)*δ) * (∑ i, ‖f i (w i)‖^2) := by
  have he := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => weighted f hf hd hδ h w i j
  simp only [sum_add_distrib] at he
  rw [inner_total (𝕜:=𝕜) (fun i => f i (w i)),
    inner_total (𝕜:=𝕜) (fun i => D (f i (w i))),
    weight_sum (fun i => ‖f i (w i)‖^2),← map_sum,hw,norm_zero] at he
  linarith only [he]

omit [DecidableEq I] in
theorem energy_cap (hf : ∀ i, (f i).IsSymmetricProjection) {w : H} {r : ℝ} (hr : 0 < r)
    (h : ‖∑ i, f i w‖^2 ≤ r * (∑ i, ‖f i w‖^2)) :
    (∑ i, ‖f i w‖^2) ≤ r * ‖w‖^2 := by
  have he := square_tangent (𝕜:=𝕜) w (∑ i, f i w) r
  have hi (i : I) : RCLike.re (inner 𝕜 w (f i w)) = ‖f i w‖^2 := by
    rw [inner_re_symm,ip_proj (hf i)]
  rw [inner_sum,map_sum] at he
  simp only [hi] at he
  apply le_of_mul_le_mul_left _ hr
  linarith only [he,h]

end Background
end QGCT.Intersection
