module

public import QGCT.Tomography.Flat

/-!
# An exact test of membership using two extensions of a reflection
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

variable {K D : Submodule ℂ E} [K.HasOrthogonalProjection] [D.HasOrthogonalProjection]

theorem residual (D : Submodule ℂ E) [D.HasOrthogonalProjection] (v : E) :
    v - D.reflection v ∈ Dᗮ := by
  rw [reflection_apply,two_smul,show v - (D.starProjection v + D.starProjection v - v) =
    (v - D.starProjection v) + (v - D.starProjection v) by abel]
  exact Dᗮ.add_mem (sub_starProjection_mem_orthogonal _) (sub_starProjection_mem_orthogonal _)

theorem composed (h : K ≤ D) (v : E) :
    K.reflection (D.reflection v) = K.reflection v + v - D.reflection v := by
  have hh := reflection_mem_subspace_orthogonalComplement_eq_neg
    (orthogonal_le h (residual D v))
  rw [map_sub] at hh
  rw [sub_eq_iff_eq_add] at hh
  calc
    _ = K.reflection v - (-(v - D.reflection v)) := by rw [hh]; abel
    _ = _ := by abel

theorem commute (h : K ≤ D) (v : E) :
    D.reflection (K.reflection v) = K.reflection (D.reflection v) := by
  have hp : K.reflection v + v ∈ D := by
    rw [reflection_apply,sub_add_cancel,two_smul]
    exact h (K.add_mem (K.starProjection_apply_mem v) (K.starProjection_apply_mem v))
  have he := reflection_mem_subspace_eq_self hp
  rw [map_add] at he
  rw [composed h]
  exact eq_sub_of_add_eq he

theorem test_self (v : E) (he : ⟪v,D.reflection v⟫_ℂ = ⟪v,v⟫_ℂ) : v ∈ D := by
  have h := (mem_orthogonal D (v - D.reflection v)).mp (residual D v)
  have hp : D.reflection v + v ∈ D := by
    rw [reflection_apply,sub_add_cancel,two_smul]
    exact D.add_mem (D.starProjection_apply_mem v) (D.starProjection_apply_mem v)
  have hz : ⟪v,v - D.reflection v⟫_ℂ = 0 := by rw [inner_sub_right,he,sub_self]
  have hh := h _ hp
  rw [inner_add_left,hz,add_zero] at hh
  have hx : v - D.reflection v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by
    rw [inner_sub_left,hz,hh,sub_zero])
  exact (reflection_eq_self_iff v).mp (sub_eq_zero.mp hx).symm

theorem distinguishes (h : K ≤ D) (v : E)
    (he : ⟪v,K.reflection v⟫_ℂ = ⟪v,K.reflection (D.reflection v)⟫_ℂ) : v ∈ D := by
  rw [composed h,inner_sub_right,inner_add_right] at he
  apply test_self v
  exact add_left_cancel ((eq_sub_iff_add_eq.mp he))

end QGCT.Tomography
