module

public import QGCT.Marked.Jump
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Integral norm bounds at a chosen embedding
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Module

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K] {x : K}

theorem all_places (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
  rw [← norm_prod,← Algebra.norm_eq_prod_embeddings]
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hh : a ≠ 0 := by
    intro he
    exact (Algebra.norm_ne_zero_iff.mpr hx) (by rw [← ha,he,map_zero])
  rw [← ha,← IsScalarTower.algebraMap_apply]
  change 1 ≤ ‖(a : ℂ)‖
  rw [Complex.norm_intCast,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hh

theorem place_bound (hi : IsIntegral ℤ x) (hx : x ≠ 0) (σ : K →ₐ[ℚ] ℂ)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ x‖ ≤ B) :
    1 ≤ ‖σ x‖ * B ^ finrank ℚ K := by
  have he := all_places hi hx
  rw [← mul_prod_erase univ (fun τ : K →ₐ[ℚ] ℂ => ‖τ x‖) (mem_univ σ)] at he
  apply he.trans
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine le_trans (b := ∏ _ ∈ univ.erase σ, B)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun τ _ => h τ)) ?_
  rw [prod_const,card_erase_of_mem (mem_univ σ),card_univ,AlgHom.card]
  exact pow_le_pow_right₀ hB (Nat.sub_le _ _)

theorem expanding (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    (σ : K →ₐ[ℚ] ℂ) (hs : ‖σ x‖ < 1) : ∃ τ : K →ₐ[ℚ] ℂ, 1 < ‖τ x‖ := by
  by_contra! h
  have he := place_bound hi hx σ le_rfl h
  rw [one_pow,mul_one] at he
  exact hs.not_ge he

end QGCT.Circle
