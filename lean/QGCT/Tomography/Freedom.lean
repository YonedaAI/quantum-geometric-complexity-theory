module

public import QGCT.Tomography.Nested

/-!
# Two involutive extensions of prescribed gate values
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

variable {I : Type*} (A : Experiment E) (x : I → E) (L : ℕ) (b : Bool)

def patch (T : E →ₗᵢ[ℂ] E) (ht : ∀ v, T (T v) = v) : Experiment E where
  op c := if c = b then T else A.op c
  twice c v := by split <;> [exact ht _; exact A.twice c _]

@[simp] theorem patch_here (T : E →ₗᵢ[ℂ] E) (ht : ∀ v, T (T v) = v) :
    (patch A b T ht).op b = T := ite_eq_left rfl

theorem patch_other {c : Bool} (hc : c ≠ b) (T : E →ₗᵢ[ℂ] E) (ht : ∀ v, T (T v) = v) :
    (patch A b T ht).op c = A.op c := ite_eq_right hc

def gateSpace := plus (state A x L) (fun j => A.op b (state A x L j))

theorem gate_le : gateSpace A x L b ≤ branch A x L b := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact (branch A x L b).add_mem (subset_span ⟨(false,j),rfl⟩) (subset_span ⟨(true,j),rfl⟩)

variable [Fintype I]

instance : FiniteDimensional ℂ (gateSpace A x L b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem gate_reflect (j : Index I L) :
    (gateSpace A x L b).reflection (state A x L j) = A.op b (state A x L j) := by
  have h : Paired (state A x L) (fun k => A.op b (state A x L k)) :=
    ⟨fun _ _ => ((A.op b).inner_map_map _ _).symm,fun _ _ => (A.symm b _ _).symm⟩
  let : (plus (state A x L) (fun k => A.op b (state A x L k))).HasOrthogonalProjection :=
    (inferInstance : (gateSpace A x L b).HasOrthogonalProjection)
  exact exchange h j

def variant (flag : Bool) : Experiment E :=
  let K := gateSpace A x L b
  let D := branch A x L b
  if flag then
    patch A b (D.reflection.trans K.reflection).toLinearIsometry (fun v => by
      change K.reflection (D.reflection (K.reflection (D.reflection v))) = v
      rw [commute (show K ≤ D from gate_le ..),reflection_reflection,reflection_reflection])
  else
    patch A b K.reflection.toLinearIsometry (reflection_reflection _)

theorem variant_on (flag : Bool) (v : E) :
    (variant A x L b flag).op b v =
      (gateSpace A x L b).reflection (if flag then (branch A x L b).reflection v else v) := by
  cases flag <;> simp only [variant,Bool.false_eq_true,↓reduceIte,patch] <;> rfl

theorem variant_agrees (flag c : Bool) (j : Index I L) :
    (variant A x L b flag).op c (state A x L j) = A.op c (state A x L j) := by
  by_cases hc : c = b
  · subst c
    have hv : state A x L j ∈ branch A x L b := subset_span ⟨(false,j),rfl⟩
    rw [variant_on,reflection_mem_subspace_eq_self hv,ite_self,gate_reflect]
  cases flag <;> simp only [variant,Bool.false_eq_true,↓reduceIte,patch,hc]

end QGCT.Tomography
