module

public import QGCT.Transfer.RankInequality
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Trace comparisons without any dependence on ambient dimension

All operators are on a finite-dimensional real or complex space. Only
the actual projected directions count in the trace estimates.
-/

@[expose] public section
noncomputable section
open Module Finset
open scoped Classical

namespace QGCT.Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {P Q D : End 𝕜 H}

def tr (A : End 𝕜 H) : ℝ := RCLike.re (LinearMap.trace 𝕜 H A)

theorem tr_comm (A B : End 𝕜 H) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [LinearMap.trace_mul_comm]

theorem tr_sum {I : Type*} (s : Finset I) (u : I → End 𝕜 H) :
    tr (∑ i ∈ s, u i) = ∑ i ∈ s, tr (u i) := by simp only [tr, map_sum]

theorem tr_add (A B : End 𝕜 H) : tr (A+B) = tr A + tr B := by simp only [tr, map_add]
theorem tr_sub (A B : End 𝕜 H) : tr (A-B) = tr A - tr B := by simp only [tr, map_sub]

theorem tr_smul (a : ℝ) (A : End 𝕜 H) : tr ((a:𝕜) • A) = a * tr A := by
  simp [tr, RCLike.mul_re]

variable [FiniteDimensional 𝕜 H]

theorem tr_proj (hp : P.IsSymmetricProjection) :
    tr P = (finrank 𝕜 (LinearMap.range P) : ℝ) := by
  unfold tr
  rw [(LinearMap.IsIdempotentElem.isProj_range P hp.isIdempotentElem).trace]
  simp

theorem tr_nonneg (hp : P.IsSymmetricProjection) : 0 ≤ tr P := by
  rw [tr_proj hp]
  exact Nat.cast_nonneg _

theorem tr_bilinear (hp : P.IsSymmetric) (Q : End 𝕜 H) :
    tr (P * Q) = ∑ i, RCLike.re (inner 𝕜 (P (stdOrthonormalBasis 𝕜 H i))
                                         (Q (stdOrthonormalBasis 𝕜 H i))) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 H), map_sum]
  exact sum_congr rfl fun i _ => congrArg RCLike.re (hp _ _).symm

theorem tr_sq (hp : P.IsSymmetric) :
    tr (P * P) = ∑ i, ‖P (stdOrthonormalBasis 𝕜 H i)‖^2 := by
  rw [tr_bilinear hp]
  simp only [inner_self_eq_norm_sq]

theorem tr_norm (hp : P.IsSymmetricProjection) :
    tr P = ∑ i, ‖P (stdOrthonormalBasis 𝕜 H i)‖^2 :=
  (congrArg tr hp.isIdempotentElem).symm.trans (tr_sq hp.isSymmetric)

theorem tr_overlap (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection) :
    tr (P*Q) = ∑ i, ‖P (Q (stdOrthonormalBasis 𝕜 H i))‖^2 := by
  have he : tr (Q * (P*Q)) = tr (P*Q) := by
    rw [tr_comm, mul_assoc, hq.isIdempotentElem.eq]
  rw [← he, tr_bilinear hq.isSymmetric]
  apply sum_congr rfl
  intro i _
  let v := Q (stdOrthonormalBasis 𝕜 H i)
  change RCLike.re (inner 𝕜 v (P v)) = ‖P v‖^2
  rw [inner_re_symm v (P v), ← Angles.fixed_inner hp (LinearMap.mem_range_self _ v) v,
    inner_self_eq_norm_sq]

theorem tr_overlap_le (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection) :
    tr (P*Q) ≤ tr Q := by
  rw [tr_overlap hp hq, tr_norm hq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (Angles.contract hp _) _

theorem tr_lower (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection) {c : ℝ}
    (h : ∀ x ∈ LinearMap.range Q, c * ‖x‖^2 ≤ ‖P x‖^2) : c * tr Q ≤ tr (P*Q) := by
  rw [tr_overlap hp hq, tr_norm hq, mul_sum]
  exact sum_le_sum fun _ _ => h _ (LinearMap.mem_range_self _ _)

theorem tr_upper (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {c d : ℝ} (hd' : 0 ≤ d)
    (h : ∀ x ∈ LinearMap.range Q, ‖P x‖^2 ≤ c * ‖x‖^2 + d * ‖D x‖^2) :
    tr (P*Q) ≤ c * tr Q + d * tr D := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show tr (D*Q) ≤ tr D by rw [tr_comm]; exact tr_overlap_le hq hd) hd'))
  rw [tr_overlap hp hq, tr_overlap hd hq, tr_norm hq, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => h _ (LinearMap.mem_range_self _ _)

theorem tr_young (hp : P.IsSymmetric) (hq : Q.IsSymmetricProjection) (r : ℝ) :
    2*r*tr (P*Q) ≤ tr (P*P) + r^2 * tr Q := by
  have hh : (P - (r : 𝕜) • Q).IsSymmetric :=
    hp.sub (hq.isSymmetric.smul (by simp))
  have hs : 0 ≤ tr ((P - (r : 𝕜) • Q) * (P - (r : 𝕜) • Q)) := by
    rw [tr_sq hh]
    exact sum_nonneg fun i _ => sq_nonneg _
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, hq.isIdempotentElem.eq, tr_sub, tr_sub, tr_sub] at hs
  simp only [tr_smul, tr_comm Q P] at hs
  linarith

end QGCT.Contextual
