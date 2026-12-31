module

public import QGCT.Contextual.Residual

/-!
# A uniform gap between containment and spanning

A point lying on a hyperplane is nearly contained on the measurement
side. A point outside it spans the tested space together with it. After
the common component has been removed, the two trace correlations have
separated coefficients 2/3 and 5/8, even up to half defect.
-/

@[expose] public section
noncomputable section
open Module

namespace QGCT.Contextual

open Angles

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {P Q W D : End 𝕜 H}

theorem incidence (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hw : W.IsSymmetricProjection) (hP : Near W P) (h : Near Q P) :
    (2/3:ℝ)*tr (rem W Q) ≤ tr (rem W P * rem W Q) := by
  apply tr_lower (rem_proj W hp) (rem_proj W hq)
  rintro _ ⟨x, rfl⟩
  exact retain hP hp hw (rem_ortho hq hw x) (h _ (rem_le W Q (LinearMap.mem_range_self _ _)))

theorem inner_sum (hd : D.IsSymmetricProjection) (hw : W.IsSymmetricProjection)
    (hD : Near W D) {x y : H} (hx : W x = 0) (hy : W y = 0) :
    RCLike.re (inner 𝕜 x (D y)) ≤ ‖x‖ * (‖rem W D y‖ + ‖y‖/4) := by
  have h1 := re_inner_le_norm (𝕜 := 𝕜) x (rem W D y)
  rw [rem, LinearMap.sub_apply, inner_sub_right, map_sub] at h1
  have h2 := (re_inner_le_norm (𝕜 := 𝕜) (core W D x) (core W D y)).trans
    (mul_le_mul (core_small hD hd hw hx) (core_small hD hd hw hy) (norm_nonneg _)
      (by positivity))
  rw [(core_proj W D).isSymmetric, fixed (core_proj W D) (LinearMap.mem_range_self _ _)] at h2
  rw [rem, LinearMap.sub_apply]
  linarith only [h1,h2]

theorem nonincident_norm (hp : P.IsSymmetricProjection)
    (hw : W.IsSymmetricProjection) (hd : D.IsSymmetricProjection) (hD : Near W D)
    {y : H} (hy : W y = 0) (h : ‖D y - P y‖ ≤ (1/2:ℝ)*‖y‖) :
    ‖rem W P y‖^2 ≤ (5/8:ℝ)*‖y‖^2 + 10*‖rem W D y‖^2 := by
  let x := rem W P y
  have hm : x ∈ LinearMap.range (rem W P) := LinearMap.mem_range_self _ _
  have ht := inner_sum hd hw hD (rem_ortho hp hw y) hy
  have hu := (re_inner_le_norm (𝕜 := 𝕜) x (P y - D y)).trans
    (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact h : ‖P y-D y‖ ≤ (1/2:ℝ)*‖y‖)
      (norm_nonneg _))
  rw [inner_sub_right, fixed_inner hp (rem_le W P hm),
    ← fixed_inner (rem_proj W hp) hm y, map_sub, inner_self_eq_norm_sq] at hu
  have hn : ‖x‖ ≤ 3/4*‖y‖ + ‖rem W D y‖ := by
    by_cases hz : x = 0
    · rw [hz,norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    change RCLike.re (inner 𝕜 x (D y)) ≤ ‖x‖ * _ at ht
    linarith only [hu, ht]
  change ‖x‖^2 ≤ _
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖y‖ - 12*‖rem W D y‖)]

theorem nonincidence (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hw : W.IsSymmetricProjection) (hd : D.IsSymmetricProjection) (hD : Near W D)
    (h : ∀ y ∈ LinearMap.range Q, ‖D y - P y‖ ≤ (1/2:ℝ)*‖y‖) :
    tr (rem W P * rem W Q) ≤ (5/8:ℝ)*tr (rem W Q) + 10 * tr (rem W D) := by
  apply tr_upper (rem_proj W hp) (rem_proj W hq) (rem_proj W hd) (by norm_num)
  rintro _ ⟨x, rfl⟩
  exact nonincident_norm hp hw hd hD (rem_ortho hq hw x)
    (h _ (rem_le W Q (LinearMap.mem_range_self _ _)))

end QGCT.Contextual
