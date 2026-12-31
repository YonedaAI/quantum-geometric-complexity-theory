module

public import QGCT.Tomography.Factor

/-!
# Isometric alignment along a common Gram table
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {J : Type*} [Fintype J] {x y : J → E}

theorem norm_combination (h : gram ℂ x = gram ℂ y) (a : J → ℂ) :
    ‖Fintype.linearCombination ℂ x a‖ = ‖Fintype.linearCombination ℂ y a‖ := by
  have he := star_dotProduct_gram_mulVec x a a
  rw [h,star_dotProduct_gram_mulVec,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,← RCLike.ofReal_pow] at he
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective he.symm)

theorem glue [FiniteDimensional ℂ E] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X Y : V →ₗ[ℂ] E) (h : ∀ a, ‖X a‖ = ‖Y a‖) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ a, U (X a) = Y a := by
  obtain ⟨s,hs⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  have he (v : X.range) : X (s v) = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs v)
  let f : X.range →ₗᵢ[ℂ] E := {
    toLinearMap := Y.comp s
    norm_map' := fun v => by
      change ‖Y (s v)‖ = ‖v.val‖
      rw [← h,he] }
  refine ⟨f.extend,fun a => ?_⟩
  change f.extend (X.rangeRestrict a).val = _
  rw [f.extend_apply]
  change Y (s (X.rangeRestrict a)) = Y a
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero,← h,map_sub,he]
  simp

theorem align [FiniteDimensional ℂ E] (h : gram ℂ x = gram ℂ y) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ j, U (x j) = y j := by
  obtain ⟨U,hu⟩ := glue _ _ (norm_combination h)
  refine ⟨U,fun j => ?_⟩
  simpa [Fintype.linearCombination_apply,Pi.single_apply] using hu (Pi.single j 1)

omit [Fintype J] in
theorem same {i j : J} (h : (gram ℂ x) i i = (gram ℂ x) i j)
    (h' : (gram ℂ x) j i = (gram ℂ x) j j) : x i = x j := by
  rw [← sub_eq_zero,← @inner_self_eq_zero ℂ]
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [gram_apply] at h h'
  rw [h,h',sub_self,sub_self,sub_self]

end QGCT.Tomography
