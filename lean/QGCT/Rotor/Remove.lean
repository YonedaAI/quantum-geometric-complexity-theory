module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Removing one direction from an invariant subspace of an isometry
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def rest (F : Submodule ℂ E) (u : E) := F ⊓ LinearMap.ker (innerₛₗ ℂ u)

def residueVec (u v : E) := v - ⟪u,v⟫_ℂ • u

variable {F : Submodule ℂ E} {u v : E}

theorem rest_iff : v ∈ rest F u ↔ v ∈ F ∧ ⟪u,v⟫_ℂ = 0 := Iff.rfl

theorem unit_inner (h : ‖u‖ = 1) : ⟪u,u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,h]
  simp

theorem rest_lt (hu : u ∈ F) (hn : ‖u‖ = 1) : rest F u < F := by
  refine lt_iff_le_not_ge.mpr ⟨inf_le_left,fun h => ?_⟩
  exact one_ne_zero ((unit_inner hn).symm.trans (rest_iff.mp (h hu)).2)

theorem perpendicular (hn : ‖u‖ = 1) : ⟪u,residueVec u v⟫_ℂ = 0 := by
  rw [residueVec,inner_sub_right,inner_smul_right,unit_inner hn,mul_one,sub_self]

theorem residual (hu : u ∈ F) (hn : ‖u‖ = 1) (hv : v ∈ F) :
    residueVec u v ∈ rest F u :=
  rest_iff.mpr ⟨F.sub_mem hv (F.smul_mem _ hu),perpendicular hn⟩

theorem norm_residual (hn : ‖u‖ = 1) (v : E) :
    ‖⟪u,v⟫_ℂ‖^2 + ‖residueVec u v‖^2 = ‖v‖^2 := by
  have he : ⟪⟪u,v⟫_ℂ • u,residueVec u v⟫_ℂ = 0 := by
    rw [inner_smul_left,perpendicular hn,mul_zero]
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
  rw [show ⟪u,v⟫_ℂ • u + residueVec u v = v from add_sub_cancel _ _,
    norm_smul,hn,mul_one] at hh
  simpa only [sq] using hh.symm

theorem remaining (hw : v ∈ rest F u) (x : E) :
    ⟪v,residueVec u x⟫_ℂ = ⟪v,x⟫_ℂ := by
  rw [residueVec,inner_sub_right,inner_smul_right,inner_eq_zero_symm.mp (rest_iff.mp hw).2,
    mul_zero,sub_zero]

theorem restricts (T : E →ₗᵢ[ℂ] E) (hf : ∀ v ∈ F, T v ∈ F)
    {z : Circle} (he : T u = (z:ℂ) • u) (v : E) (hv : v ∈ rest F u) :
    T v ∈ rest F u := by
  obtain ⟨hm,hi⟩ := rest_iff.mp hv
  refine rest_iff.mpr ⟨hf _ hm,?_⟩
  have hh := T.inner_map_map u v
  rw [hi,he,inner_smul_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by simp [Circle.coe_ne_zero])

end QGCT.Rotor
