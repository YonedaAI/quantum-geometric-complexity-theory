module

public import QGCT.Intersection.Test

/-!
# A common direction annihilating the background term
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

namespace Background

theorem annihilate [FiniteDimensional 𝕜 H] (P D S : End 𝕜 H)
    (hr : finrank 𝕜 (LinearMap.range D) < finrank 𝕜 (LinearMap.range P)) :
    ∃ w ∈ LinearMap.range P, w ≠ 0 ∧ D (S w) = 0 := by
  let f := D.rangeRestrict.comp (S.comp (LinearMap.range P).subtype)
  by_contra! h
  apply hr.not_ge
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  apply Subtype.ext
  exact by_contra fun hn => h v v.property hn (congrArg Subtype.val hv)

theorem between (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ δ*‖x‖) (w z : H) :
    2*RCLike.re (inner 𝕜 (P w) (Q z)) ≤
      2*RCLike.re (inner 𝕜 (D (P w)) (D (Q z))) + δ*(‖P w‖^2 + ‖Q z‖^2) := by
  have hb := h (Q z)
  rw [Angles.fixed hq (LinearMap.mem_range_self _ _),norm_sub_rev] at hb
  have he := (re_inner_le_norm (𝕜:=𝕜) (P w) _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [inner_sub_right,map_sub,Angles.fixed_inner hp (LinearMap.mem_range_self _ _)] at he
  rw [Angles.fixed_inner hd (LinearMap.mem_range_self _ _),hd.isSymmetric]
  linarith only [he,mul_nonneg hδ (sq_nonneg (‖P w‖-‖Q z‖))]

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem weighted (f : I → End 𝕜 H) (hf : ∀ i, (f i).IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (hδ : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x : H, ‖D x - f i (f j x)‖ ≤ δ*‖x‖)
    (w : I → H) (i j : I) :
    2*RCLike.re (inner 𝕜 (f i (w i)) (f j (w j))) ≤
      2*RCLike.re (inner 𝕜 (D (f i (w i))) (D (f j (w j)))) +
      (if i = j then 1 else δ)*(‖f i (w i)‖^2+‖f j (w j)‖^2) := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,inner_self_eq_norm_sq,inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖D (f i (w i))‖]
  rw [ite_eq_right he]
  exact between (hf i) (hf j) hd hδ (h i j he) (w i) (w j)

end Background
end QGCT.Intersection
