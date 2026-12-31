module

public import QGCT.Transfer.Projectors

/-!
# A four-operator comparison

The ranges of P and Q are projected onto a common space T. When the
projections lose little norm, a large overlap of their images forces a
large rank for any approximation D to PQ. Only the action on the kernel
of D inside the range of Q is needed. The error constants may differ.
-/

@[expose] public section
noncomputable section

open Module

namespace QGCT.Angles

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q T D : Module.End 𝕜 H} {a b c : ℝ}

private theorem sharp_scalar (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 + b ^ 2 + c < 1) :
    (a * b + c) ^ 2 < (1 - a ^ 2) * (1 - b ^ 2) := by
  have u : 0 < 1 - a ^ 2 - b ^ 2 := by linarith
  have v : a * b + c < a * b + (1 - a ^ 2 - b ^ 2) := by linarith
  have w := pow_lt_pow_left₀ v (add_nonneg (mul_nonneg ha hb) hc) (by decide : (2:ℕ) ≠ 0)
  linarith only [w, mul_nonneg u.le (sq_nonneg (a-b))]

/-- Two nonzero vectors close to the same subspace with exactly the same
projection cannot be almost orthogonal. The asymmetric constants give
a sharp strict test for the sum of the three squared errors. -/
theorem asymmetric (ht : T.IsSymmetricProjection)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (a * b + c) ^ 2 < (1 - a ^ 2) * (1 - b ^ 2)) (hb' : b < 1)
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (he : T u = T v)
    (hu' : ‖u - T u‖ ≤ a * ‖u‖) (hv' : ‖v - T v‖ ≤ b * ‖v‖) :
    c * (‖u‖ * ‖v‖) < RCLike.re (inner 𝕜 u v) := by
  have h1 := projected_sq ht hu'
  rw [he] at h1
  have h2 := projected_sq ht hv'
  have hb2 : b ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hb' hb (by decide : (2:ℕ) ≠ 0)
  have hp := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have h3 : (a*b+c) * (‖u‖ * ‖v‖) < ‖T v‖ ^ 2 := by
    apply (sq_lt_sq₀ (mul_nonneg (add_nonneg (mul_nonneg ha hb) hc) hp.le) (sq_nonneg _)).mp
    have h12 := mul_le_mul h1 h2
      (mul_nonneg (sub_nonneg.mpr hb2.le) (sq_nonneg _)) (sq_nonneg _)
    linarith only [h12, mul_lt_mul_of_pos_right h (pow_pos hp 2)]
  have hsplit : inner 𝕜 (u - T u) (v - T v) =
      inner 𝕜 u v - inner 𝕜 (T v) (T v) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      fixed_inner ht (LinearMap.mem_range_self T u) v, sub_self, sub_zero,
      ← ht.isSymmetric u v, he, ← fixed_inner ht (LinearMap.mem_range_self T v) v]
  have hrem := (re_inner_le_norm (𝕜 := 𝕜) (-(u - T u)) (v - T v)).trans
    (mul_le_mul (by rw [norm_neg]; exact hu') hv' (norm_nonneg _) ((norm_nonneg _).trans hu'))
  rw [inner_neg_left, hsplit, map_neg, map_sub, inner_self_eq_norm_sq] at hrem
  linarith only [h3, hrem]

/-- The first output records a difference of projections and the second
records the low-rank correction. -/
def comparison (P Q T D : Module.End 𝕜 H) :
    (LinearMap.range P × LinearMap.range Q) →ₗ[𝕜] (LinearMap.range T × LinearMap.range D) :=
  ((restrictRange P T).coprod (-(restrictRange Q T))).prod
    ((restrictRange Q D).comp (LinearMap.snd _ _ _))

theorem comparison_injective (ht : T.IsSymmetricProjection) (hp : P.IsSymmetricProjection)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : a < 1) (hb' : b < 1)
    (h : (a * b + c) ^ 2 < (1 - a ^ 2) * (1 - b ^ 2))
    (hP : ∀ u ∈ LinearMap.range P, ‖u - T u‖ ≤ a * ‖u‖)
    (hQ : ∀ v ∈ LinearMap.range Q, ‖v - T v‖ ≤ b * ‖v‖)
    (hD : ∀ v ∈ LinearMap.range Q, D v = 0 → ‖P v‖ ≤ c * ‖v‖) :
    Function.Injective (comparison P Q T D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ he
  have heq : T u.val = T v.val := by
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact congrArg (fun p => p.1.val) he
  have hz : D v.val = 0 := congrArg (fun p => p.2.val) he
  by_cases hv : v.val = 0
  · have hu : u.val = 0 := by
      by_contra hn
      exact nonzero ha' (hP u u.property) hn (by rw [heq, hv, map_zero])
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
  have hu : u.val ≠ 0 := fun hx => nonzero hb' (hQ v v.property) hv (by rw [← heq, hx, map_zero])
  have lo := asymmetric ht ha hb hc h hb' hu hv heq (hP _ u.property) (hQ _ v.property)
  have up := (re_inner_le_norm (𝕜 := 𝕜) u.val (P v.val)).trans
    (mul_le_mul_of_nonneg_left (hD _ v.property hz) (norm_nonneg _))
  rw [fixed_inner hp u.property] at up
  linarith only [lo, up]

variable [FiniteDimensional 𝕜 H]

theorem rank_inequality (ht : T.IsSymmetricProjection) (hp : P.IsSymmetricProjection)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 + c < 1)
    (hP : ∀ u ∈ LinearMap.range P, ‖u - T u‖ ≤ a * ‖u‖)
    (hQ : ∀ v ∈ LinearMap.range Q, ‖v - T v‖ ≤ b * ‖v‖)
    (hD : ∀ v ∈ LinearMap.range Q, D v = 0 → ‖P v‖ ≤ c * ‖v‖) :
    finrank 𝕜 (LinearMap.range P) + finrank 𝕜 (LinearMap.range Q) ≤
      finrank 𝕜 (LinearMap.range T) + finrank 𝕜 (LinearMap.range D) := by
  have ha' : a < 1 := by nlinarith only [h, hc, sq_nonneg b, sq_nonneg (a-1)]
  have hb' : b < 1 := by nlinarith only [h, hc, sq_nonneg a, sq_nonneg (b-1)]
  have hi := comparison_injective ht hp ha hb hc ha' hb' (sharp_scalar ha hb hc h) hP hQ hD
  simpa only [finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

theorem rank_inequality_sq (ht : T.IsSymmetricProjection) (hp : P.IsSymmetricProjection)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 + c ^ 2 < 3/4)
    (hP : ∀ u ∈ LinearMap.range P, ‖u - T u‖ ≤ a * ‖u‖)
    (hQ : ∀ v ∈ LinearMap.range Q, ‖v - T v‖ ≤ b * ‖v‖)
    (hD : ∀ v ∈ LinearMap.range Q, D v = 0 → ‖P v‖ ≤ c * ‖v‖) :
    finrank 𝕜 (LinearMap.range P) + finrank 𝕜 (LinearMap.range Q) ≤
      finrank 𝕜 (LinearMap.range T) + finrank 𝕜 (LinearMap.range D) :=
  rank_inequality ht hp ha hb hc (by linarith only [h, sq_nonneg (c-1/2)]) hP hQ hD

end QGCT.Angles

namespace QGCT.ProjectiveLift

variable {X 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {δ : ℝ} (L : ProjectiveLift X 𝕜 H δ)

/-- Supermodularity of ranks, with any common upper event as ambient space. -/
theorem rank_supermodular (hd : δ < 1/2) {A B C : Set X} (ha : A ⊆ C) (hb : B ⊆ C) :
    L.rank A + L.rank B ≤ L.rank C + L.rank (A ∩ B) := by
  have hd2 := pow_lt_pow_left₀ hd L.nonneg (by decide : (2:ℕ) ≠ 0)
  apply Angles.rank_inequality (L.project C) (L.project A) L.nonneg L.nonneg L.nonneg
    (by linarith) (L.gap ha) (L.gap hb)
  intro v hv hz
  have h := L.defect A B v
  rw [Angles.fixed (L.project B) hv, hz, zero_sub, norm_neg] at h
  exact h

end QGCT.ProjectiveLift
