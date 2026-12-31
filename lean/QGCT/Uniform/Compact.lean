module

public import QGCT.Uniform.Observables

/-!
# Compact perturbations on the word space

On a compact set of square-summable vectors, coordinates vanish at
infinity uniformly. Conversely, any bounded operator with finitely many
nonzero rows factors through finitely many coordinate evaluations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal ComplexConjugate
open Filter Set

namespace QGCT.Uniform

theorem Reading.symmetric (f : Reading) : f.observable.toLinearMap.IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [ContinuousLinearMap.coe_coe,Reading.observable_apply,RCLike.inner_apply,
    map_mul,Complex.conj_ofReal]
  ring

theorem detect_projection (A : Set Word) :
    (detect A).observable.toLinearMap.IsSymmetricProjection := by
  refine ⟨?_,(detect A).symmetric⟩
  exact congrArg ContinuousLinearMap.toLinearMap (detect_idempotent A)

theorem vector_tail (v : Hilbert) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in cofinite, ‖v x‖ < ε := by
  have h : Summable (fun x => ‖v x‖^2) := by
    simpa using (lp.memℓp v).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const
    (show 0 < ε^2 by positivity)] with x hx
  nlinarith [norm_nonneg (v x)]

theorem compact_tail {T : Operator} (hc : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in cofinite, ∀ v : Hilbert, ‖v‖ ≤ 1 → ‖T v x‖ < ε := by
  have hc' : IsCompactOperator T.toLinearMap := hc
  obtain ⟨K,hK,hT⟩ := hc'.image_closedBall_subset_compact 1
  obtain ⟨S,_,hs,h⟩ := hK.finite_cover_balls (half_pos hε)
  have he : ∀ᶠ x in cofinite, ∀ w ∈ S, ‖w x‖ < ε/2 :=
    (eventually_all_finite hs).mpr fun _ _ => vector_tail _ (half_pos hε)
  filter_upwards [he] with x hx
  intro v hv
  have h₁ : T v ∈ K := hT ⟨v, by simpa using hv,rfl⟩
  obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (h h₁)
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  have hn : ‖T v x - w x‖ ≤ ‖T v - w‖ :=
    lp.norm_apply_le_norm (by norm_num) (T v - w) x
  linarith only [hx w hw,hw',hn,norm_le_norm_sub_add (T v x) (w x)]

theorem finite_rows_compact (T : Operator) (h : ∀ᶠ x in cofinite, ∀ v, T v x = 0) :
    IsCompactOperator T := by
  classical
  let S := (eventually_cofinite.mp h).toFinset
  let g (x : Word) (v : Hilbert) : Hilbert := lp.single 2 x (T v x)
  have he : (⇑T) = ∑ x ∈ S, g x := by
    funext v
    apply lp.ext
    funext y
    rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    have hy : ∀ x : Word, g x v y = if y = x then T v x else 0 := by
      intro x
      simp only [g,lp.single_apply,Pi.single_apply]
    simp only [hy, Finset.sum_ite_eq]
    split
    · rfl
    next h' =>
      have hh : ∀ u, T u y = 0 := by simpa [S] using h'
      exact hh v
  rw [he]
  apply Finset.sum_induction _ IsCompactOperator (fun _ _ => IsCompactOperator.add)
    isCompactOperator_zero
  intro x _
  exact (isCompactOperator_of_locallyCompactSpace_dom
    ((lp.evalCLM ℂ (fun _ : Word => ℂ) 2 x).comp T)).clm_comp
      (lp.singleContinuousLinearMap ℂ (fun _ : Word => ℂ) 2 x)

end QGCT.Uniform
