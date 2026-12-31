module

public import QGCT.Quantum.Centroid
public import QGCT.Quantum.Measurement
public import Mathlib.Tactic.FieldSimp

/-!
# Attainment of the centroid bound

A rank-one effect equalizes the reference error and the individual alternative
errors when each alternative has the same inner products with the reference and
with their mean. The construction also covers a zero residual, without choosing
a direction in a zero-dimensional orthogonal complement.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open InnerProductSpace (rankOne)
open Cslib.Quantum (POVM)

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalized rank-one effect, allowed to have an eigenvalue below one. -/
def scaledRankOne (v : H) (D : ℝ) : H →ₗ[ℂ] H :=
  ((D⁻¹ : ℝ) : ℂ) • (rankOne ℂ v v).toLinearMap

lemma scaledRankOne_symmetric (v : H) (D : ℝ) : (scaledRankOne v D).IsSymmetric :=
  LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) (InnerProductSpace.isSymmetric_rankOne_self v)

lemma prob_scaledRankOne (v : H) (D : ℝ) (x : H) :
    prob (scaledRankOne v D) x = ‖inner ℂ v x‖ ^ 2 / D := by
  change (inner ℂ x (((D⁻¹ : ℝ) : ℂ) • (inner ℂ v x • v))).re = _
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x v, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]

lemma scaledRankOne_isEffect (v : H) (D : ℝ) (hD : 0 < D) (hv : ‖v‖ ^ 2 ≤ D) :
    IsEffect (scaledRankOne v D) := by
  intro x
  rw [prob_scaledRankOne]
  refine ⟨by positivity, (div_le_iff₀ hD).mpr ?_⟩
  calc
    _ ≤ (‖v‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ ≤ ‖x‖ ^ 2 * D := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- Unnormalized vector used for the optimal rank-one effect. Division by zero
is total in Lean, so if the residual vanishes the second term is zero. -/
def direction (a b : H) : H :=
  ((1 + ‖residual a b‖ : ℝ) : ℂ) • a -
    (conj (inner ℂ a b) / (‖residual a b‖ : ℂ)) • residual a b

lemma direction_norm_le (a b : H) (ha : ‖a‖ = 1) :
    ‖direction a b‖ ^ 2 ≤ 1 + ‖b‖ ^ 2 + 2 * ‖residual a b‖ := by
  have h : ‖conj (inner ℂ a b) / (‖residual a b‖ : ℂ)‖ * ‖residual a b‖ ≤
      ‖inner ℂ a b‖ := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    by_cases hz : ‖residual a b‖ = 0
    · simp [hz]
    · rw [div_mul_cancel₀ _ hz]
  rw [direction, norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    inner_residual_zero a b ha, mul_zero, mul_zero, map_zero, mul_zero, sub_zero,
    norm_smul, norm_smul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith only [residual_sq a b ha, pow_le_pow_left₀ (by positivity) h 2]

lemma direction_inner_reference (a b : H) (ha : ‖a‖ = 1) :
    inner ℂ (direction a b) a = ((1 + ‖residual a b‖ : ℝ) : ℂ) := by
  rw [direction, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_eq_zero_symm.mpr (inner_residual_zero a b ha), mul_zero, sub_zero,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ha]
  simp

lemma direction_inner_alternative (a b y : H) (ha : ‖a‖ = 1)
    (hay : inner ℂ a y = inner ℂ a b) (hby : inner ℂ b y = inner ℂ b b) :
    inner ℂ (direction a b) y = inner ℂ a b := by
  have h : inner ℂ (residual a b) y = (‖residual a b‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, residual_sq a b ha, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow, residual, inner_sub_left, inner_smul_left, hay, hby,
      inner_self_eq_norm_sq_to_K, Complex.conj_mul']
    rfl
  rw [direction, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    hay, h, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, Complex.ofReal_add,
    Complex.ofReal_one]
  by_cases hz : (‖residual a b‖ : ℂ) = 0
  · simp [hz]
  · field_simp
    ring

/-- Common candidate for the optimal test against the whole family. -/
def centroidTest (a b : H) : H →ₗ[ℂ] H :=
  scaledRankOne (direction a b) (1 + ‖b‖ ^ 2 + 2 * ‖residual a b‖)

theorem centroidTest_symmetric (a b : H) : (centroidTest a b).IsSymmetric :=
  scaledRankOne_symmetric _ _

theorem centroidTest_isEffect (a b : H) (ha : ‖a‖ = 1) : IsEffect (centroidTest a b) :=
  scaledRankOne_isEffect _ _ (by positivity) (direction_norm_le a b ha)

theorem centroidTest_reference (a b : H) (ha : ‖a‖ = 1) :
    1 - prob (centroidTest a b) a = centroidRisk a b := by
  have hD : 0 < 1 + ‖b‖ ^ 2 + 2 * ‖residual a b‖ := by positivity
  rw [centroidTest, prob_scaledRankOne, direction_inner_reference a b ha, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, centroidRisk]
  field_simp
  linarith only [residual_sq a b ha]

theorem centroidTest_alternative (a b y : H) (ha : ‖a‖ = 1)
    (hay : inner ℂ a y = inner ℂ a b) (hby : inner ℂ b y = inner ℂ b b) :
    prob (centroidTest a b) y = centroidRisk a b := by
  rw [centroidTest, prob_scaledRankOne, direction_inner_alternative a b y ha hay hby]
  rfl

lemma centroidRisk_unit (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    centroidRisk a b = (1 - Real.sqrt (1 - ‖inner ℂ a b‖ ^ 2)) / 2 := by
  have hs := residual_sq a b ha
  rw [hb, one_pow] at hs
  rw [centroidRisk, hb, one_pow, ← hs, Real.sqrt_sq (norm_nonneg _)]
  have hd : 0 < 1 + 1 + 2 * ‖residual a b‖ := by positivity
  field_simp
  linarith only [hs]

section Minimax

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

private lemma outcome_isEffect (M : POVM Bool ι) :
    IsEffect (Matrix.toEuclideanLin (M.effect true)) := by
  intro v
  rw [prob_matrix]
  change 0 ≤ M.prob v true ∧ M.prob v true ≤ ‖v‖ ^ 2
  rw [← M.sum_prob, Fintype.sum_bool]
  exact ⟨M.prob_nonneg v true, le_add_of_nonneg_right (M.prob_nonneg v false)⟩

/-- Exact minimax criterion for a single measurement against many alternatives.
The equal-inner-product hypotheses are checked explicitly for hidden singletons.
The outcome `true` declares the reference state. -/
theorem ensemble_minimax_iff [Fintype Ω] (a : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (y : Ω → EuclideanSpace ℂ ι)
    (h₀ : ∀ i, inner ℂ a (y i) = inner ℂ a (centroid w y))
    (h₁ : ∀ i, inner ℂ (centroid w y) (y i) = inner ℂ (centroid w y) (centroid w y))
    (ε : ℝ) :
    (∃ M : POVM Bool ι, 1 - M.prob a true ≤ ε ∧ ∀ i, M.prob (y i) true ≤ ε) ↔
      centroidRisk a (centroid w y) ≤ ε := by
  constructor
  · rintro ⟨M, hM, hy⟩
    apply ensemble_error_bound _ (outcome_isEffect M) a ha w hw hw₁ y ε
    · rw [prob_matrix]
      exact hM
    · calc
        _ ≤ ∑ i, w i * ε := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
          rw [prob_matrix]
          exact hy i
        _ = ε := by rw [← Finset.sum_mul, hw₁, one_mul]
  · intro h
    let b := centroid w y
    refine ⟨binaryPOVM _ (centroidTest_symmetric a b) (centroidTest_isEffect a b ha), ?_, ?_⟩
    · rw [binaryPOVM_prob, centroidTest_reference _ _ ha]
      exact h
    · intro i
      rw [binaryPOVM_prob, centroidTest_alternative _ _ _ ha (h₀ i) (h₁ i)]
      exact h

/-- Exact pairwise minimax error for arbitrary complex unit states, including
identical rays and orthogonal states. -/
theorem pair_minimax_iff (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ε : ℝ) :
    (∃ M : POVM Bool ι, 1 - M.prob a true ≤ ε ∧ M.prob b true ≤ ε) ↔
      (1 - Real.sqrt (1 - ‖inner ℂ a b‖ ^ 2)) / 2 ≤ ε := by
  rw [← centroidRisk_unit _ _ ha hb]
  constructor
  · rintro ⟨M, h₀, h₁⟩
    apply centroidRisk_le _ (outcome_isEffect M) a b ha ε
    · rw [prob_matrix]
      exact h₀
    · rw [prob_matrix]
      exact h₁
  · intro h
    refine ⟨binaryPOVM _ (centroidTest_symmetric a b) (centroidTest_isEffect a b ha), ?_, ?_⟩
    · rw [binaryPOVM_prob, centroidTest_reference _ _ ha]
      exact h
    · rw [binaryPOVM_prob, centroidTest_alternative _ _ _ ha rfl rfl]
      exact h

end Minimax

open Cslib.Quantum (tensorPowerState norm_tensorPowerState)

/-- Exact minimax criterion for two known predicates and any common witness law.
The measurement acts on the whole tuple and may depend on both candidates. -/
theorem weighted_copy_minimax_iff {W : Type*} [Fintype W] [DecidableEq W]
    (k : ℕ) (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w) (hsum : ∑ w, μ w = 1)
    (f g : W → Bool) (ε : ℝ) :
    (∃ M : POVM Bool (Fin k → W × Bool),
      1 - M.prob (tensorPowerState k (weightedState μ f)) true ≤ ε ∧
        M.prob (tensorPowerState k (weightedState μ g)) true ≤ ε) ↔
      (1 - Real.sqrt (1 - (1 - disagreement μ f g) ^ (2 * k))) / 2 ≤ ε := by
  have hu (v : W → Bool) : ‖tensorPowerState k (weightedState μ v)‖ = 1 := by
    rw [norm_tensorPowerState, weightedState_unit μ hμ hsum, one_pow]
  rw [pair_minimax_iff _ _ (hu f) (hu g), inner_tensorPowerState,
    inner_eq_one_sub_disagreement μ hμ hsum, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

end QGCT.Quantum
