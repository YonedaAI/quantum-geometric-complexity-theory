module

public import QGCT.Tomography.Optimal

/-!
# Balanced orthogonal splitting of the branch spaces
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

variable {J : Type*} (A : Experiment E) (b : Bool) (x y : J → E)

theorem paired_span (h : ∀ j, y j = x j ∨ y j = A.op b (x j)) :
    span ℂ (Set.range (pairVec A x b)) =
      span ℂ (Set.range y) ⊔ span ℂ (Set.range (fun j => A.op b (y j))) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨c,j⟩,rfl⟩
    have h₁ : y j ∈ span ℂ (Set.range y) := subset_span ⟨j,rfl⟩
    have h₂ : A.op b (y j) ∈ span ℂ (Set.range (fun k => A.op b (y k))) :=
      subset_span ⟨j,rfl⟩
    rcases h j with he|he <;> rw [he] at h₁ h₂
    · cases c
      · exact mem_sup_left h₁
      exact mem_sup_right h₂
    rw [A.twice] at h₂
    cases c
    · exact mem_sup_right h₂
    exact mem_sup_left h₁
  apply sup_le
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rcases h j with h|h <;> rw [h]
    · exact subset_span ⟨(false,j),rfl⟩
    exact subset_span ⟨(true,j),rfl⟩
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  change A.op b (y j) ∈ _
  rcases h j with h|h <;> rw [h]
  · exact subset_span ⟨(true,j),rfl⟩
  rw [A.twice]
  exact subset_span ⟨(false,j),rfl⟩

theorem paired_even [Fintype J] (h : ∀ j, y j = x j ∨ y j = A.op b (x j))
    (ho : ∀ j k, ⟪y j,A.op b (y k)⟫_ℂ = 0) :
    Even (finrank ℂ (span ℂ (Set.range (pairVec A x b)))) := by
  let z := fun j => A.op b (y j)
  have he : gram ℂ z = gram ℂ y := by
    ext j k
    exact (A.op b).inner_map_map _ _
  have hg := congrArg Matrix.rank he
  rw [gram_rank,gram_rank] at hg
  have hu : Disjoint (span ℂ (Set.range y)) (span ℂ (Set.range z)) := by
    apply IsOrtho.disjoint
    rw [isOrtho_span]
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    exact ho j k
  have : FiniteDimensional ℂ (span ℂ (Set.range y)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : FiniteDimensional ℂ (span ℂ (Set.range z)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hh := finrank_sup_add_finrank_inf_eq (span ℂ (Set.range y)) (span ℂ (Set.range z))
  rw [hu.eq_bot,finrank_bot,add_zero,hg] at hh
  rw [paired_span A b x y h]
  exact ⟨_,hh⟩

end QGCT.Tomography
