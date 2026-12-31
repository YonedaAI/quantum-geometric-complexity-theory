module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Binary tests on pure states

All vectors may live in the entire joint space of a measurement. No restriction on
factorization, local operations, or the basis of the test is imposed. The upper bound
needs only the real quadratic form bounds satisfied by every binary POVM effect.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The probability of the designated decision on a unit input. -/
def prob (A : H →ₗ[ℂ] H) (x : H) : ℝ := (inner ℂ x (A x)).re

/-- Quadratic bounds for a binary test. They are used even on unnormalized vectors.
For lower bounds, we can allow any linear map meeting these bounds since only
its Hermitian part affects the real quadratic form. -/
def IsEffect (A : H →ₗ[ℂ] H) : Prop :=
  ∀ v : H, 0 ≤ prob A v ∧ prob A v ≤ ‖v‖ ^ 2

/-- Sum of conditional errors when the designated decision means the input was `x`. -/
def errorSum (A : H →ₗ[ℂ] H) (x y : H) : ℝ := 1 - prob A x + prob A y

@[simp] lemma prob_one (v : H) :
    prob 1 v = ‖v‖ ^ 2 := by
  unfold prob
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

lemma prob_sub (A B : H →ₗ[ℂ] H) (v : H) :
    prob (A - B) v = prob A v - prob B v := by
  simp only [prob, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]

lemma prob_compl (A : H →ₗ[ℂ] H) (v : H) :
    prob (1 - A) v = ‖v‖ ^ 2 - prob A v := by
  rw [prob_sub, prob_one]

lemma IsEffect.compl {A : H →ₗ[ℂ] H} (hA : IsEffect A) : IsEffect (1 - A) := by
  intro v
  rw [prob_compl]
  exact ⟨sub_nonneg.mpr (hA v).2, sub_le_self _ (hA v).1⟩

private lemma prob_sub_smul (A : H →ₗ[ℂ] H) (x y : H) (z : ℂ) :
    prob A (x - z • y) =
      prob A x - (z * inner ℂ x (A y)).re
        - (conj z * inner ℂ y (A x)).re
        + ‖z‖ ^ 2 * prob A y := by
  unfold prob
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

lemma prob_real_smul (A : H →ₗ[ℂ] H) (x : H) (r : ℝ) :
    prob A ((r : ℂ) • x) = r ^ 2 * prob A x := by
  simp only [prob, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Conditional errors weighted by the squared norms of possibly unnormalized
inputs. This lets one incorporate arbitrary prior weights into the vectors. -/
def weightedError (A : H →ₗ[ℂ] H) (x y : H) : ℝ := ‖x‖ ^ 2 - prob A x + prob A y

lemma weightedError_nonneg (A : H →ₗ[ℂ] H) (hA : IsEffect A) (x y : H) :
    0 ≤ weightedError A x y :=
  add_nonneg (sub_nonneg.mpr (hA x).2) (hA y).1

/-- The cross terms involving the unknown test cancel between complementary outcomes. -/
private lemma two_tests (A : H →ₗ[ℂ] H) (hA : IsEffect A) (x y : H) (z : ℂ) :
    2 * (z * inner ℂ x y).re ≤
      weightedError A x y + ‖z‖ ^ 2 * weightedError A y x := by
  have h := add_nonneg (hA.compl (x - z • y)).1 (hA (y - conj z • x)).1
  rw [prob_sub_smul, prob_sub_smul, starRingEnd_self_apply,
      Complex.norm_conj, prob_compl, prob_compl] at h
  have hsym : inner ℂ y x = conj (inner ℂ x y) := (inner_conj_symm y x).symm
  simp only [LinearMap.sub_apply, one_apply_eq_self,
    inner_sub_right, hsym, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  unfold weightedError
  simp only [Complex.mul_re]
  linarith only [h]

/-- Homogeneous binary discrimination bound. The discriminant argument covers
the endpoints, including zero vectors and vanishing errors. -/
theorem homogeneous_overlap_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A) (x y : H) :
    ‖inner ℂ x y‖ ^ 2 ≤ weightedError A x y * weightedError A y x := by
  let c := inner ℂ x y
  let e := weightedError A x y
  let d := weightedError A y x
  change ‖c‖ ^ 2 ≤ e * d
  rcases (sq_nonneg ‖c‖).eq_or_lt with hc | hc
  · rw [← hc]
    exact mul_nonneg (weightedError_nonneg A hA x y) (weightedError_nonneg A hA y x)
  have poly (t : ℝ) : 0 ≤ (‖c‖ ^ 2 * d) * (t * t) + (-2 * ‖c‖ ^ 2) * t + e := by
    have h := two_tests A hA x y ((t : ℂ) * conj c)
    change 2 * (((t : ℂ) * conj c) * c).re ≤
      e + ‖(t : ℂ) * conj c‖ ^ 2 * d at h
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
    linarith only [h]
  have hd := discrim_le_zero poly
  unfold discrim at hd
  apply le_of_mul_le_mul_left _ hc
  linarith only [hd]

/-- Pure-state binary discrimination bound in polynomial form. -/
theorem overlap_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖inner ℂ x y‖ ^ 2 ≤ errorSum A x y * (2 - errorSum A x y) := by
  have h := homogeneous_overlap_bound A hA x y
  rw [weightedError, weightedError, hx, hy] at h
  unfold errorSum
  linarith only [h]

/-- Squared difference of outcome probabilities, valid for a joint test. -/
theorem bias_sq_le (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (prob A x - prob A y) ^ 2 ≤ 1 - ‖inner ℂ x y‖ ^ 2 := by
  have h := overlap_bound A hA x y hx hy
  unfold errorSum at h
  linarith only [h]

/-- The equal-prior error obeys the pure-state Helstrom bound. -/
theorem equal_prior_error_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 - Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2)) / 2 ≤ errorSum A x y / 2 := by
  have h := Real.le_sqrt_of_sq_le (bias_sq_le A hA x y hx hy)
  unfold errorSum
  linarith only [h]

/-- A weaker distance form convenient for hybrid arguments. -/
theorem distance_bound (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 - errorSum A x y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h := overlap_bound A hA x y hx hy
  have hr := Complex.re_le_norm (inner ℂ x y)
  rw [norm_sub_sq (𝕜 := ℂ), hx, hy]
  change (1 - errorSum A x y) ^ 2 ≤ 1 ^ 2 - 2 * (inner ℂ x y).re + 1 ^ 2
  linarith only [h, hr, sq_nonneg (1 - ‖inner ℂ x y‖)]

end QGCT.Quantum
