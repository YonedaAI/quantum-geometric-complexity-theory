module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# When nearby subspaces remain distinguishable

We work with vectors throughout, so that a single error bound applies under
arbitrary changes of basis. The angle bound for a triangle of subspaces is
sharp when two lines make angles of opposite sign with a common line.
-/

@[expose] public section

noncomputable section

open Module

namespace QGCT.Angles

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q : Module.End 𝕜 H} {δ : ℝ}

def restrictRange (P Q : Module.End 𝕜 H) : LinearMap.range P →ₗ[𝕜] LinearMap.range Q :=
  Q.rangeRestrict.comp (LinearMap.range P).subtype

theorem inj (h : ∀ x ∈ LinearMap.range P, Q x = 0 → x = 0) :
    Function.Injective (restrictRange P Q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun v hv => Subtype.ext (h v v.property (congrArg Subtype.val hv))

lemma fixed (hP : P.IsSymmetricProjection) {x : H} (hx : x ∈ LinearMap.range P) :
    P x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact DFunLike.congr_fun hP.isIdempotentElem y

lemma fixed_inner (hP : P.IsSymmetricProjection) {u : H} (hu : u ∈ LinearMap.range P) (v : H) :
    inner 𝕜 u (P v) = inner 𝕜 u v := by
  rw [← hP.isSymmetric u v, fixed hP hu]

lemma pythagoras (hP : P.IsSymmetricProjection) (x : H) :
    ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm x (P x),
      ← fixed_inner hP (LinearMap.mem_range_self P x) x, inner_self_eq_norm_sq]
  ring

lemma contract (hP : P.IsSymmetricProjection) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [pythagoras hP x, sq_nonneg ‖x - P x‖]

lemma projected_sq (hP : P.IsSymmetricProjection) {x : H}
    (h : ‖x - P x‖ ≤ δ * ‖x‖) : (1 - δ ^ 2) * ‖x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
  linarith only [pythagoras hP x, pow_le_pow_left₀ (norm_nonneg _) h 2]

lemma nonzero (hd : δ < 1) {x : H} (h : ‖x - P x‖ ≤ δ * ‖x‖) (hx : x ≠ 0) :
    P x ≠ 0 := by
  intro he
  rw [he, sub_zero] at h
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hd).not_ge h

/-- A shared image in a third subspace forces a lower bound on overlap.
The vectors need not be normalized or of the same length. -/
theorem overlap (hQ : Q.IsSymmetricProjection) (hd : δ ^ 2 ≤ 1)
    {u v : H} (e : Q u = Q v)
    (hu : ‖u - Q u‖ ≤ δ * ‖u‖) (hv : ‖v - Q v‖ ≤ δ * ‖v‖) :
    (1 - 2 * δ ^ 2) * (‖u‖ * ‖v‖) ≤ RCLike.re (inner 𝕜 u v) := by
  have hu' := projected_sq hQ hu
  rw [e] at hu'
  have hmain : (1 - δ ^ 2) * (‖u‖ * ‖v‖) ≤ ‖Q v‖ ^ 2 := by
    linarith only [hu', projected_sq hQ hv,
      mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (‖u‖ - ‖v‖))]
  have hsplit : inner 𝕜 (u - Q u) (v - Q v) =
      inner 𝕜 u v - inner 𝕜 (Q v) (Q v) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      fixed_inner hQ (LinearMap.mem_range_self Q u) v, sub_self, sub_zero,
      ← hQ.isSymmetric u v, e, ← fixed_inner hQ (LinearMap.mem_range_self Q v) v]
  have hrem := (re_inner_le_norm (𝕜 := 𝕜) (-(u - Q u)) (v - Q v)).trans
    (mul_le_mul (by rw [norm_neg]; exact hu) hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  rw [inner_neg_left, hsplit, map_neg, map_sub, inner_self_eq_norm_sq] at hrem
  linarith only [hmain, hrem]

variable [FiniteDimensional 𝕜 H]

/-- If the two ranks agree, the projection of the first range covers the second. -/
theorem lift (hd : δ < 1)
    (h : ∀ x ∈ LinearMap.range P, ‖x - Q x‖ ≤ δ * ‖x‖)
    (eq : finrank 𝕜 (LinearMap.range P) = finrank 𝕜 (LinearMap.range Q))
    {v : H} (hv : v ∈ LinearMap.range Q) : ∃ u ∈ LinearMap.range P, Q u = v := by
  have hi : Function.Injective (restrictRange P Q) := inj fun x hx hzero =>
    by_contra fun hne => nonzero hd (h x hx) hne hzero
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi ⟨v, hv⟩
  exact ⟨u, u.property, congrArg Subtype.val hu⟩

/-- Equal rank makes a one-sided distance bound symmetric, without changing its constant. -/
theorem reverse_gap (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hn : 0 ≤ δ) (hd : δ < 1)
    (h : ∀ x ∈ LinearMap.range P, ‖x - Q x‖ ≤ δ * ‖x‖)
    (eq : finrank 𝕜 (LinearMap.range P) = finrank 𝕜 (LinearMap.range Q))
    {v : H} (hv : v ∈ LinearMap.range Q) : ‖v - P v‖ ≤ δ * ‖v‖ := by
  obtain ⟨u, hu, e⟩ := lift hd h eq hv
  by_cases hz : u = 0
  · rw [← e, hz]; simp
  have hb : ‖v‖ ^ 2 ≤ ‖u‖ * ‖P v‖ := by
    have r := re_inner_le_norm (𝕜 := 𝕜) u (P v)
    rw [fixed_inner hP hu, inner_re_symm u v, ← fixed_inner hQ hv u, e,
        inner_self_eq_norm_sq] at r
    exact r
  have hc := projected_sq hQ (h u hu)
  rw [e] at hc
  have hm : (1 - δ ^ 2) * ‖v‖ ^ 2 ≤ ‖P v‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hz) 2)
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v‖),
        pow_le_pow_left₀ (sq_nonneg ‖v‖) hb 2]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))).mp
  linarith only [pythagoras hP v, hm]

omit [FiniteDimensional 𝕜 H] in
lemma on_kernel (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection) (hn : 0 ≤ δ)
    (h : ∀ x ∈ LinearMap.range Q, ‖x - P x‖ ≤ δ * ‖x‖)
    {y : H} (hy : P y = 0) : ‖Q y‖ ≤ δ * ‖y‖ := by
  by_cases hz : Q y = 0
  · rw [hz, norm_zero]; exact mul_nonneg hn (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  have hq := (re_inner_le_norm (𝕜 := 𝕜) (Q y - P (Q y)) y).trans
    (mul_le_mul_of_nonneg_right (h (Q y) (LinearMap.mem_range_self _ _)) (norm_nonneg _))
  rw [inner_sub_left, hP.isSymmetric, hy, inner_zero_right, sub_zero,
    ← fixed_inner hQ (LinearMap.mem_range_self Q y) y, inner_self_eq_norm_sq] at hq
  linarith only [hq]

/-- The full operator distance has the same bound as the one-sided gap. -/
theorem close (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hn : 0 ≤ δ) (hd : δ < 1)
    (h : ∀ x ∈ LinearMap.range P, ‖x - Q x‖ ≤ δ * ‖x‖)
    (eq : finrank 𝕜 (LinearMap.range P) = finrank 𝕜 (LinearMap.range Q))
    (x : H) : ‖P x - Q x‖ ≤ δ * ‖x‖ := by
  have hf : P (x - P x) = 0 := by rw [map_sub, fixed hP (LinearMap.mem_range_self _ _), sub_self]
  have h1 := h (P x) (LinearMap.mem_range_self P x)
  have h2 := on_kernel hP hQ hn (fun _ hv => reverse_gap hP hQ hn hd h eq hv) hf
  have hy := pythagoras hQ (P x - Q x)
  rw [map_sub, fixed hQ (LinearMap.mem_range_self _ _), sub_sub_sub_cancel_right,
      ← norm_sub_rev (Q x) (Q (P x)), ← map_sub] at hy
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))).mp
  linarith only [hy, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    pow_le_pow_left₀ (norm_nonneg _) h2 2, congrArg (fun t => δ ^ 2 * t) (pythagoras hP x)]

end QGCT.Angles
