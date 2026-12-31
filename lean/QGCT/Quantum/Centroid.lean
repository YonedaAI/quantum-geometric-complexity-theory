module

public import QGCT.Quantum.Discrimination

/-!
# A lower bound for one effect against a family

An alternative is selected once, and its state may already include all copies.
The positive-input error is averaged over this choice. Positivity allows us to
replace the average of quadratic forms by the quadratic form at the mean vector.
This vector generally has norm less than one. We then use a particular pair of
prior weights in the homogeneous overlap inequality.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Mean

variable {Ω : Type*} [Fintype Ω]

/-- A vector average, distinct from a mixture of density matrices. -/
def centroid (w : Ω → ℝ) (y : Ω → H) : H := ∑ i, (w i : ℂ) • y i

lemma inner_centroid_left (w : Ω → ℝ) (y : Ω → H) (v : H) :
    inner ℂ (centroid w y) v = ∑ i, (w i : ℂ) * inner ℂ (y i) v := by
  simp only [centroid, sum_inner, inner_smul_left, Complex.conj_ofReal]

lemma inner_centroid_right (w : Ω → ℝ) (y : Ω → H) (v : H) :
    inner ℂ v (centroid w y) = ∑ i, (w i : ℂ) * inner ℂ v (y i) := by
  simp only [centroid, inner_sum, inner_smul_right]

/-- Quadratic Jensen inequality, by expanding the nonnegative deviations. -/
theorem prob_centroid_le (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (y : Ω → H) :
    prob A (centroid w y) ≤ ∑ i, w i * prob A (y i) := by
  let b := centroid w y
  have l : ∑ i, w i * (inner ℂ (y i) (A b)).re = prob A b := by
    unfold prob
    calc
      _ = (inner ℂ (centroid w y) (A b)).re := by
        simp only [inner_centroid_left, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := rfl
  have r : ∑ i, w i * (inner ℂ b (A (y i))).re = prob A b := by
    have hb : A b = centroid w (fun i => A (y i)) := by simp [b, centroid]
    rw [prob, hb]
    simp only [inner_centroid_right, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (hA (y i - b)).1
  simp only [prob, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, mul_sub,
    sum_sub_distrib] at h
  rw [l, r, ← sum_mul, hw₁] at h
  change prob A b ≤ _
  unfold prob at *
  linarith only [h]

end Mean

/-- Two possibly unnormalized alternatives and nonnegative prior weights. -/
theorem prior_overlap_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A) (x y : H)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * β * ‖inner ℂ x y‖ ^ 2 ≤
      (α * (‖x‖ ^ 2 - prob A x) + β * prob A y) *
        (β * (‖y‖ ^ 2 - prob A y) + α * prob A x) := by
  have h := homogeneous_overlap_bound A hA ((Real.sqrt α : ℂ) • x) ((Real.sqrt β : ℂ) • y)
  simp only [weightedError, prob_real_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt hα, Real.sq_sqrt hβ] at h
  linarith only [h]

/-- Pure-state Bayesian error lower bound for any prior. -/
theorem bayes_error_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 - Real.sqrt (1 - 4 * p * (1 - p) * ‖inner ℂ x y‖ ^ 2)) / 2 ≤
      p * (1 - prob A x) + (1 - p) * prob A y := by
  have h := prior_overlap_bound A hA x y p (1 - p) hp.1 (sub_nonneg.mpr hp.2)
  rw [hx, hy] at h
  have hsq : (1 - 2 * (p * (1 - prob A x) + (1 - p) * prob A y)) ^ 2 ≤
      1 - 4 * p * (1 - p) * ‖inner ℂ x y‖ ^ 2 := by linarith only [h]
  linarith only [Real.le_sqrt_of_sq_le hsq]

/-- Component of the centroid orthogonal to a unit reference state. -/
def residual (a b : H) : H := b - inner ℂ a b • a

lemma inner_residual_zero (a b : H) (ha : ‖a‖ = 1) :
    inner ℂ a (residual a b) = 0 := by
  simp [residual, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha]

lemma residual_sq (a b : H) (ha : ‖a‖ = 1) :
    ‖residual a b‖ ^ 2 = ‖b‖ ^ 2 - ‖inner ℂ a b‖ ^ 2 := by
  have h : b = residual a b + inner ℂ a b • a := (sub_add_cancel _ _).symm
  have horth : inner ℂ (residual a b) (inner ℂ a b • a) = 0 := by
    rw [inner_smul_right, inner_eq_zero_symm.mpr (inner_residual_zero a b ha), mul_zero]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← h, norm_smul, ha, mul_one] at hn
  linarith only [hn]

/-- Candidate minimax error for a reference state and a mean alternative. -/
def centroidRisk (a b : H) : ℝ :=
  ‖inner ℂ a b‖ ^ 2 / (1 + ‖b‖ ^ 2 + 2 * ‖residual a b‖)

private lemma risk_algebra (h s z e : ℝ) (hh₀ : 0 ≤ h) (hs : 0 ≤ s) (hsq : s ^ 2 = h - z)
    (hbound : (h + s) * (1 + s) * z ≤ e * (h + s + (1 + s) * h - e)) :
    z ≤ e := by
  have hh : 0 ≤ h + 1 := by
    exact add_nonneg hh₀ zero_le_one
  have hz : (h + s) * (1 + s) * z = z * (h + s + (1 + s) * h - z) := by
    linarith only [congrArg (· * z) hsq]
  rw [hz] at hbound
  by_contra! he
  have hp : 0 ≤ h + s + (1 + s) * h - 2 * z := by
    linarith only [hsq, mul_nonneg hs hh, sq_nonneg s]
  have hpos := mul_pos (sub_pos.mpr he)
    (show 0 < h + s + (1 + s) * h - z - e by linarith)
  linarith only [hbound, hpos]

/-- The alternative vector need not be normalized. Choose the prior weights
`‖b‖² + s` and `1 + s`, with `s` the residual norm. -/
theorem centroidRisk_le (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (a b : H) (ha : ‖a‖ = 1) (ε : ℝ)
    (h₀ : 1 - prob A a ≤ ε) (h₁ : prob A b ≤ ε) :
    centroidRisk a b ≤ ε := by
  let h := ‖b‖ ^ 2
  let s := ‖residual a b‖
  have hα : 0 ≤ h + s := add_nonneg (sq_nonneg _) (norm_nonneg _)
  have hβ : 0 ≤ 1 + s := add_nonneg zero_le_one (norm_nonneg _)
  have hprior := prior_overlap_bound A hA a b _ _ hα hβ
  rw [ha, one_pow] at hprior
  let e := (h + s) * (1 - prob A a) + (1 + s) * prob A b
  have hle : ‖inner ℂ a b‖ ^ 2 ≤ e := by
    apply risk_algebra h s _ e (sq_nonneg _) (norm_nonneg _) (residual_sq a b ha)
    unfold e h at *
    linarith only [hprior]
  unfold centroidRisk
  rw [div_le_iff₀ (by positivity)]
  refine hle.trans ?_
  change e ≤ ε * (1 + h + 2 * s)
  unfold e
  linarith only [mul_le_mul_of_nonneg_left h₀ hα, mul_le_mul_of_nonneg_left h₁ hβ]

/-- A single test is used for every possible alternative. Its error on the
reference and its average error on the alternatives cannot both beat this risk. -/
theorem ensemble_error_bound {Ω : Type*} [Fintype Ω]
    (A : H →ₗ[ℂ] H) (hA : IsEffect A) (a : H) (ha : ‖a‖ = 1)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (y : Ω → H)
    (ε : ℝ) (h₀ : 1 - prob A a ≤ ε) (hy : (∑ i, w i * prob A (y i)) ≤ ε) :
    centroidRisk a (centroid w y) ≤ ε :=
  centroidRisk_le A hA a _ ha ε h₀ ((prob_centroid_le A hA w hw hw₁ y).trans hy)

end QGCT.Quantum
