module

public import QGCT.Circle.Ultrametric

/-!
# An expanding algebraic image beats all fixed corrections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Module Filter Polynomial IntermediateField
variable {n r s q : ℕ} {a : ℂ} {z : Fin n → ℂ}

theorem residual (ha : a ≠ 0) {c : Fin r → ℂ} (he : Corrected z s a c) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ B) :
    ‖prefixValue z s a⁻¹‖ ≤ (∑ j, ‖c j‖) * B * ‖a⁻¹‖ ^ s := by
  have h : prefixValue z s a⁻¹ = fringe z s c * (a⁻¹)^s := by
    unfold Corrected at he
    rw [← he,inv_pow,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]
  rw [h,norm_mul,norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold fringe
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h : s+i.val ≤ n
  · exact coeff_bound hh h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [degree_nodes]; omega),norm_zero]
    exact hB

theorem residual_exclusion (ha : 1 < ‖a‖) (c : Fin r → ℂ) (d : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ n, s ≤ n → n ≤ 3*s → ∀ z : Fin n → ℂ,
      (∀ i, ‖z i‖ = 1) → Spread d z → ¬ Corrected z s a c := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans ha).ne'
  have h0 := norm_pos_iff.mpr (inv_ne_zero ha0)
  have h1 : ‖a⁻¹‖ < 1 := by rw [norm_inv,inv_lt_one₀ (zero_lt_one.trans ha)]; exact ha
  obtain ⟨b,hb,hh⟩ := exclude d h0 h1 (sum_nonneg (s := univ) (fun j _ => norm_nonneg (c j)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop N] with s hs
  intro n hn hn' z hz hd he
  obtain ⟨hh,hl⟩ := hN n (hs.trans hn) z hz hd
  exact (hl s hn' _ (inv_ne_zero ha0) le_rfl).not_ge
    (residual ha0 he (pow_nonneg (zero_le_one.trans hb.le) _) hh)

theorem corrected_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (α : K) (σ : K →ₐ[ℚ] ℂ) (hσ : 1 < ‖σ α‖) (c : Fin r → K) :
    ∀ᶠ s : ℕ in atTop, ∀ n, s ≤ n → n ≤ 3*s → ∀ z : Fin n → ℂ, Function.Injective z →
      ∀ q : ℕ, 0 < q → (∀ i, z i ^ q = 1) → ¬ Corrected z s (α : ℂ) (K.val ∘ c) := by
  filter_upwards [residual_exclusion hσ (σ ∘ c) (2 * finrank ℚ K),eventually_gt_atTop 0]
    with s hs h0
  intro n hn hn' z hi q hq hz he
  obtain ⟨S,τ,w,hτ,hw,hu,hd⟩ := embedded σ (h0.trans_le hn) hq hz hi
  have hh : Corrected w s (algebraMap K S α) (algebraMap K S ∘ c) := by
    apply (map_corrected (algebraMap S ℂ)).mp
    have hz' : algebraMap S ℂ ∘ w = z := funext hw
    have hc : algebraMap S ℂ ∘ (algebraMap K S ∘ c) = K.val ∘ c := rfl
    rw [hz',hc]
    exact he
  have he' := (map_corrected τ).mpr hh
  have hc : τ ∘ (algebraMap K S ∘ c) = σ ∘ c := funext fun i => hτ (c i)
  rw [hc,hτ] at he'
  exact hs n hn hn' _ hu hd he'

end QGCT.Circle
