module

public import QGCT.Circle.Norm

/-!
# Extending a fixed embedding without losing the discriminant

The loss depends on the degree of the fixed base field, not on the
degree needed to adjoin the spectrum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Module

variable {K L : Type*} [Field K] [Field L] [CharZero K]
  [Algebra K L] [FiniteDimensional K L] {B : ℝ} {x : L}

theorem relative_bound (σ : K →ₐ[ℚ] ℂ) (h : ∀ τ : L →+* ℂ, ‖τ x‖ ≤ B) :
    ‖σ (Algebra.norm K x)‖ ≤ B ^ finrank K L := by
  let : Algebra K ℂ := σ.toRingHom.toAlgebra
  change ‖algebraMap K ℂ _‖ ≤ _
  rw [Algebra.norm_eq_prod_embeddings,norm_prod,← AlgHom.card K L ℂ,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => h τ.toRingHom

theorem extension_bound (σ : K →ₐ[ℚ] ℂ) (hb : 1 ≤ B) (h : 1 ≤ ‖σ (Algebra.norm K x)‖ * B ^ finrank K L) :
    ∃ τ : L →+* ℂ, (∀ a : K, τ (algebraMap K L a) = σ a) ∧ 1 ≤ ‖τ x‖ * B := by
  let : Algebra K ℂ := σ.toRingHom.toAlgebra
  obtain ⟨τ,hτ⟩ := exists_max_image univ (fun g : L →ₐ[K] ℂ => ‖g x‖ * B) (by
    rw [← card_pos,card_univ,AlgHom.card]
    exact finrank_pos)
  refine ⟨τ.toRingHom,fun a => τ.commutes a,?_⟩
  change 1 ≤ ‖algebraMap K ℂ _‖ * _ at h
  rw [Algebra.norm_eq_prod_embeddings,norm_prod,← AlgHom.card K L ℂ,← card_univ,
    ← prod_const,← prod_mul_distrib] at h
  by_contra! hl
  have hB := zero_lt_one.trans_le hb
  have he : (∏ g : L →ₐ[K] ℂ, ‖g x‖ * B) ≤ (‖τ x‖ * B) ^ Fintype.card (L →ₐ[K] ℂ) := by
    rw [← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun g hg => hτ.2 g hg)
  have hc : 0 < Fintype.card (L →ₐ[K] ℂ) := Fintype.card_pos_iff.mpr ⟨τ⟩
  exact (pow_lt_one₀ (by positivity : 0 ≤ ‖τ x‖ * B) hl hc.ne').not_ge (h.trans he)

theorem lift [CharZero L] [FiniteDimensional ℚ K] (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    (σ : K →ₐ[ℚ] ℂ) (hB : 1 ≤ B) (h : ∀ τ : L →+* ℂ, ‖τ x‖ ≤ B) :
    ∃ τ : L →+* ℂ, (∀ a : K, τ (algebraMap K L a) = σ a) ∧
      1 ≤ ‖τ x‖ * B ^ finrank ℚ K := by
  apply extension_bound σ (one_le_pow₀ hB)
  rw [← pow_mul,mul_comm (finrank ℚ K),pow_mul]
  exact place_bound (Algebra.isIntegral_norm K hi) (Algebra.norm_ne_zero_iff.mpr hx)
    σ (one_le_pow₀ hB) (fun τ => relative_bound τ h)

end QGCT.Circle
