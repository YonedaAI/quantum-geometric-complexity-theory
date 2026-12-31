module

public import QGCT.Intersection.Slack

/-!
# Pairing the two orientations of a noncommutative defect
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

def hs2 (M : End 𝕜 H) := ∑ i, ‖M (stdOrthonormalBasis 𝕜 H i)‖^2

theorem hs2_nonneg (M : End 𝕜 H) : 0 ≤ hs2 M := sum_nonneg fun _ _ => sq_nonneg _

theorem hs2_eq (h : ∀ u v : H, inner 𝕜 (M u) v = inner 𝕜 u (S v)) :
    hs2 M = tr (S*M) := by
  rw [tr,LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 H),map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,← h,inner_self_eq_norm_sq]

theorem hs2_flip (h : ∀ u v : H, inner 𝕜 (M u) v = inner 𝕜 u (S v)) :
    hs2 M = hs2 S := by
  have h' : ∀ u v : H, inner 𝕜 (S u) v = inner 𝕜 u (M v) := by
    intro u v
    rw [← inner_conj_symm,← h,inner_conj_symm]
  rw [hs2_eq h,hs2_eq h',tr_comm]

theorem hs2_cap (hd : D.IsSymmetricProjection)
    (h : ∀ u v : H, inner 𝕜 (M u) v = inner 𝕜 u (S v)) :
    hs2 (M*D) ≤ hs2 M := by
  have h' : ∀ u v : H, inner 𝕜 ((M*D) u) v = inner 𝕜 u ((D*S) v) := by
    intro u v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,h,hd.isSymmetric]
  rw [hs2_flip h',hs2_flip h]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (Angles.contract hd _) _

omit [FiniteDimensional 𝕜 H] in
theorem part_flip (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) (u v : H) :
    inner 𝕜 (part P Q D u) v = inner 𝕜 u (part Q P D v) := by
  rw [part_apply,part_apply,inner_sub_left,inner_sub_right,inner_smul_real_left,
    inner_smul_real_right,hp.isSymmetric,hp.isSymmetric,hd.isSymmetric,hq.isSymmetric,
    hq.isSymmetric]

omit [FiniteDimensional 𝕜 H] in
theorem collapse (hd : D.IsSymmetricProjection) (M : End 𝕜 H) :
    tr (D*(M*D)) = tr (M*D) := by
  rw [tr_comm D,mul_assoc,hd.isIdempotentElem.eq]

theorem cross_symm (hd : D.IsSymmetricProjection) (hp : P.IsSymmetricProjection)
    (hq : Q.IsSymmetricProjection) : cross D P Q = cross D Q P := by
  rw [cross_eq hd hp.isSymmetric,cross_eq hd hq.isSymmetric]
  exact sum_congr rfl fun _ _ => inner_re_symm _ _

theorem through_symm (hd : D.IsSymmetricProjection) (hp : P.IsSymmetricProjection)
    (hq : Q.IsSymmetricProjection) : through D P Q = through D Q P := by
  rw [through_eq hd hp.isSymmetric,through_eq hd hq.isSymmetric]
  refine sum_congr rfl fun _ _ => ?_
  rw [← hd.isSymmetric,inner_re_symm]
end QGCT.Intersection
