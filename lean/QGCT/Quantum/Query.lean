module

public import QGCT.Quantum.Discrimination
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Hybrid bounds for coherent queries

A single oracle call is a complex linear isometric equivalence. The initial
state may include workspace, a reference system, and any common preprocessing.
Between queries the algorithm may use any unitary on the full space.

We also account for a model in which the initial state or intermediate gates
depend on the instance. Their disturbances on the reference trajectory are
charged separately, so they cannot silently be treated as free common gates.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The free initial unitary is absorbed in `x`. At step `t`, apply the oracle
and then the arbitrary unitary `U t`. Only the first `T` entries are used. -/
def queryRun (x : H) (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) : ℕ → H
  | 0 => x
  | t + 1 => U t (O (queryRun x U O t))

@[simp] theorem queryRun_norm (x : H) (U : ℕ → H ≃ₗᵢ[ℂ] H) (O : H ≃ₗᵢ[ℂ] H) (T : ℕ) :
    ‖queryRun x U O T‖ = ‖x‖ := by
  induction T with
  | zero => rfl
  | succ t ih => rw [queryRun, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- Extra disturbance from an instance-dependent start and free gates,
evaluated on a *single* reference execution with oracle `O₀`. -/
def queryLeakage (x y : H) (U V : ℕ → H ≃ₗᵢ[ℂ] H) (O₀ : H ≃ₗᵢ[ℂ] H) (T : ℕ) : ℝ :=
  ‖x - y‖ + ∑ t ∈ range T,
    ‖U t (O₀ (queryRun x U O₀ t)) - V t (O₀ (queryRun x U O₀ t))‖

@[simp] lemma queryLeakage_same (x : H) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (T : ℕ) : queryLeakage x x U U O₀ T = 0 := by
  simp [queryLeakage]

private lemma step_hybrid (x y : H) (U V O₀ O : H ≃ₗᵢ[ℂ] H) :
    ‖U (O₀ x) - V (O y)‖ ≤ ‖x - y‖ + ‖U (O₀ x) - V (O₀ x)‖ + ‖O₀ x - O x‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (U (O₀ x)) (V (O₀ x)) (V (O y))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (O₀ x) (O x) (O y)
  rw [← map_sub, LinearIsometryEquiv.norm_map] at h₁ h₂
  linarith only [h₁, h₂]

/-- Telescoping estimate including possible nonoracle access to the instance.
Every oracle disturbance is measured on the same reference trajectory. -/
theorem query_hybrid_with_leakage (x y : H) (U V : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ O : H ≃ₗᵢ[ℂ] H) (T : ℕ) :
    ‖queryRun x U O₀ T - queryRun y V O T‖ ≤ queryLeakage x y U V O₀ T +
      ∑ t ∈ range T, ‖O₀ (queryRun x U O₀ t) - O (queryRun x U O₀ t)‖ := by
  induction T with
  | zero => simp [queryRun, queryLeakage]
  | succ t ih =>
    rw [queryRun, queryRun, queryLeakage, sum_range_succ, sum_range_succ]
    apply (step_hybrid _ _ _ _ _ _).trans
    unfold queryLeakage at ih
    linarith only [ih]

theorem query_hybrid (x : H) (U : ℕ → H ≃ₗᵢ[ℂ] H) (O₀ O : H ≃ₗᵢ[ℂ] H) (T : ℕ) :
    ‖queryRun x U O₀ T - queryRun x U O T‖ ≤
      ∑ t ∈ range T, ‖O₀ (queryRun x U O₀ t) - O (queryRun x U O₀ t)‖ := by
  simpa only [queryLeakage_same, zero_add] using query_hybrid_with_leakage x x U U O₀ O T

lemma prob_gap_le_distance (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |prob A x - prob A y| ≤ ‖x - y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  have h := distance_bound A hA x y hx hy
  unfold errorSum at h
  linarith only [h]

variable {I : Type*} [Fintype I]

/-- A one-call budget on every unit vector. Weights need not sum to one.
Counting measure gives the ordinary disjoint-mask lower bound. -/
def QueryBudget (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H) (w : I → ℝ) (κ : ℝ) : Prop :=
  ∀ v : H, ‖v‖ = 1 → (∑ i, w i * ‖O₀ v - O i v‖ ^ 2) ≤ 4 * κ

private lemma weighted_hybrid_sum (x : H) (hx : ‖x‖ = 1)
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ) (hb : QueryBudget O₀ O w κ)
    (T : ℕ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h : ∀ i, d i ≤ ∑ t ∈ range T, ‖O₀ (queryRun x U O₀ t) - O i (queryRun x U O₀ t)‖) :
    (∑ i, w i * d i ^ 2) ≤ 4 * (T : ℝ) ^ 2 * κ := by
  let δ (i : I) (t : ℕ) := ‖O₀ (queryRun x U O₀ t) - O i (queryRun x U O₀ t)‖
  have hi (i : I) : d i ^ 2 ≤ (T : ℝ) * ∑ t ∈ range T, δ i t ^ 2 := by
    apply (pow_le_pow_left₀ (hd i) (h i) 2).trans
    simpa [δ] using sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℝ)) (δ i)
  calc
    _ ≤ ∑ i, w i * ((T : ℝ) * ∑ t ∈ range T, δ i t ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
    _ = (T : ℝ) * ∑ t ∈ range T, ∑ i, w i * δ i t ^ 2 := by
      rw [sum_comm (s := range T), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_left_comm]
    _ ≤ (T : ℝ) * ∑ _ ∈ range T, 4 * κ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun t _ => hb _ (by rw [queryRun_norm, hx])
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Euclidean hybrid inequality before any final measurement. -/
theorem query_distance_bound (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ) (hb : QueryBudget O₀ O w κ)
    (T : ℕ) :
    (∑ i, w i * ‖queryRun x U O₀ T - queryRun x U (O i) T‖ ^ 2) ≤
      4 * (T : ℝ) ^ 2 * κ :=
  weighted_hybrid_sum x hx U O₀ O w hw κ hb T _ (fun _ => norm_nonneg _)
    (fun i => query_hybrid x U O₀ (O i) T)

/-- Weighted Euclidean hybrid bound after deducting additional input-dependent
disturbance. It applies to a fixed final effect on the full joint space. -/
theorem query_gap_with_leakage (x : H) (hx : ‖x‖ = 1) (y : I → H) (hy : ∀ i, ‖y i‖ = 1)
    (U : ℕ → H ≃ₗᵢ[ℂ] H) (V : I → ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ) (hb : QueryBudget O₀ O w κ)
    (T : ℕ) (A : H →ₗ[ℂ] H) (hA : IsEffect A) :
    (∑ i, w i * (max 0 (|prob A (queryRun x U O₀ T) - prob A (queryRun (y i) (V i) (O i) T)| -
        queryLeakage x (y i) U (V i) O₀ T)) ^ 2) ≤ 4 * (T : ℝ) ^ 2 * κ := by
  apply weighted_hybrid_sum x hx U O₀ O w hw κ hb T _ (fun _ => le_max_left _ _)
  intro i
  apply max_le (sum_nonneg fun _ _ => norm_nonneg _)
  have hg := prob_gap_le_distance A hA (queryRun x U O₀ T) (queryRun (y i) (V i) (O i) T)
    (by rw [queryRun_norm, hx]) (by rw [queryRun_norm, hy])
  exact (sub_le_iff_le_add'.mpr (hg.trans
    (query_hybrid_with_leakage x (y i) U (V i) O₀ (O i) T)))

/-- With no other access, the weighted sum of squared acceptance gaps is at
most `4 T² κ` for any instance-independent interleaved unitaries. -/
theorem query_gap_bound (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ) (hb : QueryBudget O₀ O w κ)
    (T : ℕ) (A : H →ₗ[ℂ] H) (hA : IsEffect A) :
    (∑ i, w i * (prob A (queryRun x U O₀ T) - prob A (queryRun x U (O i) T)) ^ 2) ≤
      4 * (T : ℝ) ^ 2 * κ := by
  simpa only [queryLeakage_same, sub_zero, max_eq_right (abs_nonneg (_ : ℝ)), sq_abs] using
    query_gap_with_leakage x hx (fun _ => x) (fun _ => hx) U (fun _ => U) O₀ O w hw κ hb T A hA

end QGCT.Quantum
