module

public import QGCT.Quantum.Measurement
public import QGCT.Quantum.SignedMoments

/-!
# Binary observables and their moments

A binary POVM gives a self-adjoint contraction by assigning the two outcomes
opposite signs. A lower bound on the mean of a symmetric operator yields lower
bounds for all its even moments, also on mixed states given by pure branches.
-/

@[expose] public section

noncomputable section

open Finset
open Cslib.Quantum (POVM)
open scoped ComplexOrder

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Polarization on x and T x turns a bound on the quadratic form of
a symmetric operator into a bound on the norm of its action. -/
theorem contraction_of_symmetric {T : Module.End ℂ H} (hs : T.IsSymmetric)
    (hT : ∀ x, -‖x‖ ^ 2 ≤ prob T x ∧ prob T x ≤ ‖x‖ ^ 2) (x : H) :
    ‖T x‖ ≤ ‖x‖ := by
  have he : prob T (x + T x) - prob T (x - T x) = 4 * ‖T x‖ ^ 2 := by
    simp only [prob, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, ← hs x (T x), Complex.add_re, Complex.sub_re, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have hn := norm_add_sq (𝕜 := ℂ) x (T x)
  have hm := norm_sub_sq (𝕜 := ℂ) x (T x)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [(hT (x + T x)).2, (hT (x - T x)).1]

section Observable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary observable with true counted as +1 and false as -1. -/
def observable (M : POVM Bool V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  Matrix.toEuclideanLin (M.effect true) - Matrix.toEuclideanLin (M.effect false)

theorem observable_symmetric (M : POVM Bool V) : (observable M).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (M.posSemidef true).isHermitian).sub
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (M.posSemidef false).isHermitian)

theorem prob_observable (M : POVM Bool V) (x : EuclideanSpace ℂ V) :
    prob (observable M) x = 2 * M.prob x true - ‖x‖ ^ 2 := by
  have h := M.sum_prob x
  rw [Fintype.sum_bool] at h
  have he : prob (observable M) x = M.prob x true - M.prob x false := by
    rw [observable, prob, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    exact congrArg₂ (· - ·) (prob_matrix _ x) (prob_matrix _ x)
  linarith

theorem observable_contraction (M : POVM Bool V) (x : EuclideanSpace ℂ V) :
    ‖observable M x‖ ≤ ‖x‖ := by
  apply contraction_of_symmetric (observable_symmetric M)
  intro y
  have h := M.sum_prob y
  rw [Fintype.sum_bool] at h
  rw [prob_observable]
  constructor <;> linarith [M.prob_nonneg y true, M.prob_nonneg y false]

end Observable

variable {A : Type*} [Fintype A]

private lemma mean_inner_sq_le (v w : A → H) :
    (∑ a, (inner ℂ (v a) (w a)).re) ^ 2 ≤
      (∑ a, ‖v a‖ ^ 2) * ∑ a, ‖w a‖ ^ 2 := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun a => ‖v a‖) (fun a => ‖w a‖))
  apply sq_le_sq.mpr
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans (le_abs_self _))

private lemma logConvex_growth (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (h0 : p 0 = 1)
    (hc : ∀ k, p (k + 1) ^ 2 ≤ p k * p (k + 2)) (k : ℕ) : p 1 ^ k ≤ p k := by
  have he (n : ℕ) : p n * p 1 ≤ p (n + 1) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      by_cases h : p n = 0
      · have hh := hc n
        rw [h, zero_mul] at hh
        have hz := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
        rw [hz, zero_mul]
        exact hp _
      apply le_of_mul_le_mul_left _ ((hp n).lt_of_ne (Ne.symm h))
      calc
        _ = p (n + 1) * (p n * p 1) := by ring
        _ ≤ p (n + 1) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left ih (hp _)
        _ ≤ _ := hc n
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (hp 1)).trans (he k)

/-- Every even moment dominates the corresponding power of the mean. -/
theorem symmetric_even_moment_lower {T : Module.End ℂ H} (hT : T.IsSymmetric)
    (v : A → H) (hv : ∑ a, ‖v a‖ ^ 2 = 1) (k : ℕ) :
    ((∑ a, prob T (v a)) ^ 2) ^ k ≤ ∑ a, ‖(T ^ k) (v a)‖ ^ 2 := by
  let p (n : ℕ) := ∑ a, ‖(T ^ n) (v a)‖ ^ 2
  have hc (n : ℕ) : p (n + 1) ^ 2 ≤ p n * p (n + 2) := by
    have he (a : A) : (inner ℂ ((T ^ n) (v a)) ((T ^ (n + 2)) (v a))).re =
        ‖(T ^ (n + 1)) (v a)‖ ^ 2 := by
      rw [pow_succ' T (n + 1), mul_apply_eq_comp, ← hT _ _, ← mul_apply_eq_comp,
        ← pow_succ', inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h := mean_inner_sq_le (fun a => (T ^ n) (v a)) (fun a => (T ^ (n + 2)) (v a))
    simpa only [he] using h
  have h1 : (∑ a, prob T (v a)) ^ 2 ≤ p 1 := by
    simpa only [prob, hv, one_mul, p, pow_one] using mean_inner_sq_le v (fun a => T (v a))
  have h0 : p 0 = 1 := by simpa [p] using hv
  exact (pow_le_pow_left₀ (sq_nonneg _) h1 _).trans
    (logConvex_growth p (fun _ => sum_nonneg fun _ _ => sq_nonneg _) h0 hc k)

end QGCT.Quantum
