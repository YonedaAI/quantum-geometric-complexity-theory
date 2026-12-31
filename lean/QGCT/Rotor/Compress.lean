module

public import QGCT.Rotor.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Compression without changing any observed transition

On a finite-dimensional subspace F reflect in the intersection
with the original fixed space. Every transition with both endpoints
in F is reproduced, even if F is not invariant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (A : Experiment E) (F : Submodule ℂ E)

def fixed (b : Bool) : Submodule ℂ F :=
  LinearMap.ker ((A.op b).toLinearMap.comp F.subtype - F.subtype)

theorem fixed_iff (b : Bool) (x : F) :
    x ∈ fixed A F b ↔ A.op b x.val = x.val := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

variable [FiniteDimensional ℂ F]

def compress : Experiment F where
  op b := (fixed A F b).reflection.toLinearIsometry
  twice _ _ := Submodule.reflection_reflection _ _

theorem preserve (b : Bool) {x y : F} (h : A.op b x.val = y.val) :
    (compress A F).op b x = y := by
  let K := fixed A F b
  have hs : x+y ∈ K := by
    rw [fixed_iff,Submodule.coe_add,map_add,← h,A.twice,add_comm]
  have hd : x-y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro a ha
    have ha' := (fixed_iff A F b a).mp ha
    rw [inner_sub_right,sub_eq_zero]
    change ⟪a.val,x.val⟫_ℂ = ⟪a.val,y.val⟫_ℂ
    rw [← h,← A.symm,ha']
  have hh := K.reflection_mem_subspace_eq_self hs
  have ht := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hd
  rw [map_add] at hh
  rw [map_sub] at ht
  change K.reflection x = y
  have he : (2:ℂ) • K.reflection x = (2:ℂ) • y := by
    rw [two_smul,two_smul,show K.reflection x + K.reflection x =
      (K.reflection x + K.reflection y) + (K.reflection x - K.reflection y) by abel,hh,ht]
    abel
  exact smul_right_injective F (by norm_num : (2:ℂ) ≠ 0) he

end QGCT.Rotor
