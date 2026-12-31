module

public import QGCT.Tomography.Next

/-!
# A single Householder reflection changes any free cross entry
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

open Submodule
open scoped Submodule

variable {D : Submodule ℂ E} [D.HasOrthogonalProjection] {v w : E}

theorem has_component (hv : v ∉ D) : ∃ u ∈ Dᗮ, ⟪v,u⟫_ℂ ≠ 0 := by
  refine ⟨_,residual D v,fun h => hv (test_self v ?_)⟩
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

theorem shares_component (hv : v ∉ D) (hw : w ∉ D) :
    ∃ u ∈ Dᗮ, ⟪v,u⟫_ℂ ≠ 0 ∧ ⟪u,w⟫_ℂ ≠ 0 := by
  obtain ⟨a,ha,h₁⟩ := has_component hv
  obtain ⟨b,hb,h₂⟩ := has_component hw
  have h₃ : ⟪b,w⟫_ℂ ≠ 0 := mt inner_eq_zero_symm.mp h₂
  by_cases h : ⟪a,w⟫_ℂ = 0
  · by_cases g : ⟪v,b⟫_ℂ = 0
    · exact ⟨_, Dᗮ.add_mem ha hb, by rwa [inner_add_right,g,add_zero],
        by rwa [inner_add_left,h,zero_add]⟩
    exact ⟨b,hb,g,h₃⟩
  exact ⟨a,ha,h₁,h⟩

theorem changes_cross {u : E} (ha : ⟪v,u⟫_ℂ ≠ 0) (hb : ⟪u,w⟫_ℂ ≠ 0) :
    ⟪v,(ℂ ∙ u)ᗮ.reflection w⟫_ℂ ≠ ⟪v,w⟫_ℂ := by
  have hu : u ≠ 0 := by rintro rfl; exact ha (inner_zero_right _)
  have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hu)
  have hp := mul_ne_zero (div_ne_zero hb (pow_ne_zero 2 hn)) ha
  rw [reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,inner_sub_right,
    two_smul,inner_add_right,inner_smul_right]
  intro h
  rw [sub_eq_self,← two_mul] at h
  exact mul_ne_zero two_ne_zero hp h

end QGCT.Tomography
