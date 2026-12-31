module

public import QGCT.Quantum.QueryBits

/-!
# Search under a distribution of marked sets

An arbitrary POVM returns an address. Success means the returned address is
marked. The input-independent baseline is bounded by the largest probability
that a fixed address is marked. A hybrid estimate controls the additional
success from querying the oracle.
-/

@[expose] public section

noncomputable section

open Finset
open Cslib.Quantum (POVM)

namespace QGCT.Quantum

/-- A binary effect is a contraction for square roots of probabilities. -/
theorem sqrt_prob_le_add_distance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : Module.End ℂ H) (hA : IsEffect A) (x y : H) :
    Real.sqrt (prob A x) ≤ Real.sqrt (prob A y) + ‖x - y‖ := by
  let c := prob A x + prob A y - prob A (x - y)
  have hp (t : ℝ) : 0 ≤ prob A y * (t * t) + (-c) * t + prob A x := by
    have h := (hA (x - (t : ℂ) • y)).1
    unfold c
    simp only [prob, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h ⊢
    linarith only [h]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  have hc : c ≤ 2 * Real.sqrt (prob A x) * Real.sqrt (prob A y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hA x).1, Real.sq_sqrt (hA y).1]
    linarith only [hd]
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sub_sq, Real.sq_sqrt (hA x).1, Real.sq_sqrt (hA y).1]
  unfold c at hc
  linarith only [hc, (hA (x - y)).2]

variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]

/-- Weighted triangle inequality with the constants of the search bound. -/
private lemma weighted_search_algebra (w p q d : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, Real.sqrt (p i) ≤ Real.sqrt (q i) + d i)
    (T : ℕ) (κ : ℝ) (h₀ : (∑ i, w i * q i) ≤ κ)
    (h₁ : (∑ i, w i * d i ^ 2) ≤ 4 * (T : ℝ) ^ 2 * κ) :
    (∑ i, w i * p i) ≤ (2 * (T : ℝ) + 1) ^ 2 * κ := by
  have hκ : 0 ≤ κ := (sum_nonneg fun i _ => mul_nonneg (hw i) (hq i)).trans h₀
  let r i := w i * Real.sqrt (q i) * d i
  have hc : (∑ i, r i) ^ 2 ≤ (∑ i, w i * q i) * ∑ i, w i * d i ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => mul_nonneg (hw i) (hq i))
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => ?_)
    unfold r
    rw [mul_pow, mul_pow, Real.sq_sqrt (hq i)]
    exact le_of_eq (by ring)
  have hr : (∑ i, r i) ≤ 2 * T * κ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply hc.trans
    apply (mul_le_mul h₀ h₁ (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hκ).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ i, (w i * q i + 2 * r i + w i * d i ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
      rw [Real.sq_sqrt (hp i), add_sq, Real.sq_sqrt (hq i)] at hs
      unfold r
      linarith only [mul_le_mul_of_nonneg_left hs (hw i)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      linarith only [h₀, h₁, hr]

/-- Weight of all instances marked at the given address. For normalized
weights this is the success probability of a fixed guess. -/
def hitMass (w : I → ℝ) (g : I → X → Bool) (a : X) : ℝ :=
  ∑ i, if g i a then w i else 0

variable [DecidableEq X] [DecidableEq Z]

/-- Score the outcome of a fixed search POVM by checking the returned address.
The function `g` in the scoring rule is not given to the POVM. -/
def searchEffect (M : POVM X ((X × Z) × Bool)) (g : X → Bool) :
    Module.End ℂ (QuerySpace X Z) :=
  postprocess M fun a => if g a then 1 else 0

lemma searchEffect_isEffect (M : POVM X ((X × Z) × Bool)) (g : X → Bool) :
    IsEffect (searchEffect M g) := by
  apply postprocess_isEffect
  intro a
  cases g a <;> simp

theorem searchEffect_prob (M : POVM X ((X × Z) × Bool)) (g : X → Bool) (v : QuerySpace X Z) :
    prob (searchEffect M g) v = ∑ a ∈ accepting g, M.prob v a := by
  rw [searchEffect, prob_postprocess, accepting, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  cases g a <;> simp

/-- No input-dependent state has yet been supplied. A fixed POVM cannot
beat the best fixed address on average. -/
theorem blind_search_bound (M : POVM X ((X × Z) × Bool))
    (w : I → ℝ) (g : I → X → Bool) (κ : ℝ) (hκ : ∀ a, hitMass w g a ≤ κ)
    (v : QuerySpace X Z) (hv : ‖v‖ = 1) :
    (∑ i, w i * prob (searchEffect M (g i)) v) ≤ κ := by
  calc
    _ = ∑ a, hitMass w g a * M.prob v a := by
      simp_rw [searchEffect, prob_postprocess, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [hitMass, sum_mul]
      exact sum_congr rfl fun i _ => by cases g i a <;> simp
    _ ≤ ∑ a, κ * M.prob v a :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hκ a) (M.prob_nonneg v a)
    _ = _ := by rw [← mul_sum, M.sum_prob, hv, one_pow, mul_one]

/-- Distributional search bound. If `w` has total mass one and `κ` is the best
fixed-guess probability, `T` queries multiply it by at most `(2 T + 1)²`. -/
theorem weighted_search_bound (M : POVM X ((X × Z) × Bool))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (g : I → X → Bool) (κ : ℝ) (hκ : ∀ a, hitMass w g a ≤ κ)
    (v : QuerySpace X Z) (hv : ‖v‖ = 1)
    (U : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z) (T : ℕ) :
    (∑ i, w i * prob (searchEffect M (g i)) (queryRun v U (bitOracle Z (g i)) T)) ≤
      (2 * (T : ℝ) + 1) ^ 2 * κ := by
  let O₀ := bitOracle Z (fun _ : X => false)
  let O := fun i => bitOracle Z (g i)
  let b := queryRun v U O₀ T
  let y (i : I) := queryRun v U (O i) T
  have hb : QueryBudget O₀ O w κ := by
    apply bitOracle_budget Z (fun _ => false) g w hw
    intro a
    simpa [addressIncidence, hitMass] using hκ a
  apply weighted_search_algebra w _ (fun i => prob (searchEffect M (g i)) b)
    (fun i => ‖b - y i‖) hw
    (fun i => (searchEffect_isEffect M (g i) (y i)).1)
    (fun i => (searchEffect_isEffect M (g i) b).1) _ T κ
    (blind_search_bound M w g κ hκ b (by unfold b; rw [queryRun_norm, hv]))
    (query_distance_bound v hv U O₀ O w hw κ hb T)
  intro i
  rw [norm_sub_rev]
  exact sqrt_prob_le_add_distance _ (searchEffect_isEffect M (g i)) (y i) b

end QGCT.Quantum
