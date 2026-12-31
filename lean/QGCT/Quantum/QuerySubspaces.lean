module

public import QGCT.Quantum.Query

/-!
# Oracles differing on disjoint subspaces

No basis is specified. Orthogonal projectors support the oracle differences,
and need not span the space. Unused or disabled subspaces therefore cost nothing.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]

/-- A query family differs from the reference only on the specified subspaces. -/
def SupportedDifferences (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (P : I → Module.End ℂ H) : Prop :=
  ∀ i v, O₀ (v - P i v) = O i (v - P i v)

omit [Fintype I] in
lemma SupportedDifferences.norm_le {O₀ : H ≃ₗᵢ[ℂ] H} {O : I → H ≃ₗᵢ[ℂ] H}
    {P : I → Module.End ℂ H} (h : SupportedDifferences O₀ O P) (i : I) (v : H) :
    ‖O₀ v - O i v‖ ≤ 2 * ‖P i v‖ := by
  have he := h i v
  rw [map_sub, map_sub] at he
  have heq : O₀ v - O i v = O₀ (P i v) - O i (P i v) := sub_eq_sub_iff_sub_eq_sub.mp he
  rw [heq, two_mul]
  exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map])

omit [Fintype I] in
theorem query_hybrid_subspaces (x : H) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (P : I → Module.End ℂ H) (h : SupportedDifferences O₀ O P) (T : ℕ) (i : I) :
    ‖queryRun x U O₀ T - queryRun x U (O i) T‖ ≤
      2 * ∑ t ∈ range T, ‖P i (queryRun x U O₀ t)‖ := by
  rw [mul_sum]
  exact (query_hybrid x U O₀ (O i) T).trans (sum_le_sum fun _ _ => h.norm_le i _)

/-- A finite Bessel inequality for orthogonal projections. -/
theorem orthogonal_projection_budget (P : I → Module.End ℂ H)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (horth : ∀ i j, i ≠ j → ∀ v, inner ℂ (P i v) (P j v) = 0) (v : H) :
    ∑ i, ‖P i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let u := ∑ i, P i v
  have hpart (i : I) : inner ℂ (P i v) u = inner ℂ (P i v) (P i v) := by
    unfold u
    rw [inner_sum]
    exact sum_eq_single i (fun j _ h => horth i j h.symm v) (by simp)
  have hu : ‖u‖ ^ 2 = ∑ i, ‖P i v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), show inner ℂ u u = ∑ i, inner ℂ (P i v) u from
      sum_inner _ _ _, map_sum]
    exact sum_congr rfl fun i _ => by rw [hpart, inner_self_eq_norm_sq]
  have huv : inner ℂ u v = inner ℂ u u := by
    rw [show inner ℂ u v = ∑ i, inner ℂ (P i v) v from sum_inner _ _ _,
      show inner ℂ u u = ∑ i, inner ℂ (P i v) u from sum_inner _ _ _]
    refine sum_congr rfl fun i _ => ?_
    have hi : P i (P i v) = P i v := DFunLike.congr_fun (hP i).isIdempotentElem v
    rw [hpart, ← (hP i).isSymmetric, hi]
  have h := sq_nonneg ‖u - v‖
  rw [norm_sub_sq (𝕜 := ℂ), huv, inner_self_eq_norm_sq, hu] at h
  linarith only [h]

/-- A bounded weighted sum of query masses yields a one-call budget. -/
theorem queryBudget_of_projections (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (P : I → Module.End ℂ H) (h : SupportedDifferences O₀ O P)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (κ : ℝ)
    (hm : ∀ v : H, ‖v‖ = 1 → (∑ i, w i * ‖P i v‖ ^ 2) ≤ κ) :
    QueryBudget O₀ O w κ := by
  intro v hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm v hv) (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le i v) 2
  linarith only [mul_le_mul_of_nonneg_left hs (hw i)]

theorem queryBudget_of_orthogonal_supports (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (P : I → Module.End ℂ H) (h : SupportedDifferences O₀ O P)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (horth : ∀ i j, i ≠ j → ∀ v, inner ℂ (P i v) (P j v) = 0) :
    QueryBudget O₀ O (fun _ => 1) 1 := by
  apply queryBudget_of_projections O₀ O P h _ (fun _ => zero_le_one)
  intro v hv
  simpa only [one_mul, hv, one_pow] using orthogonal_projection_budget P hP horth v

/-- General counting-measure bound for error one third. Either orientation of
the designated outcome is allowed, independently for each alternative. -/
theorem query_count_lower_bound (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (r : ℕ) (hb : QueryBudget O₀ O (fun _ => 1) r)
    (T : ℕ) (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (hgap : ∀ i, 1 / 3 ≤ |prob A (queryRun x U O₀ T) - prob A (queryRun x U (O i) T)|) :
    Fintype.card I ≤ 36 * T ^ 2 * r := by
  have h := query_gap_bound x hx U O₀ O (fun _ => 1) (fun _ => zero_le_one) r hb T A hA
  have h' : (∑ _ : I, (1 / 3 : ℝ) ^ 2) ≤ 4 * (T : ℝ) ^ 2 * r := by
    refine le_trans (sum_le_sum fun i _ => ?_) h
    rw [one_mul, ← sq_abs (_ - _)]
    exact pow_le_pow_left₀ (by norm_num) (hgap i) _
  rw [sum_const, card_univ, nsmul_eq_mul] at h'
  have : (Fintype.card I : ℝ) ≤ 36 * (T : ℝ) ^ 2 * r := by linarith only [h']
  exact_mod_cast this

/-- Distinguishing the reference from every disjoint marked-subspace oracle
needs at least `√|I| / 6` queries, with any common workspace and gates. -/
theorem disjoint_query_lower_bound (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (O₀ : H ≃ₗᵢ[ℂ] H) (O : I → H ≃ₗᵢ[ℂ] H)
    (P : I → Module.End ℂ H) (h : SupportedDifferences O₀ O P)
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (horth : ∀ i j, i ≠ j → ∀ v, inner ℂ (P i v) (P j v) = 0)
    (T : ℕ) (A : H →ₗ[ℂ] H) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (queryRun x U O₀ T))
    (hi : ∀ i, prob A (queryRun x U (O i) T) ≤ 1 / 3) :
    Fintype.card I ≤ 36 * T ^ 2 := by
  have hb : QueryBudget O₀ O (fun _ => 1) ((1 : ℕ) : ℝ) := by
    simpa using queryBudget_of_orthogonal_supports O₀ O P h hP horth
  have hg (i : I) :
      1 / 3 ≤ |prob A (queryRun x U O₀ T) - prob A (queryRun x U (O i) T)| :=
    le_trans (by linarith only [h₀, hi i]) (le_abs_self _)
  simpa only [mul_one] using query_count_lower_bound x hx U O₀ O 1 hb T A hA hg

end QGCT.Quantum
