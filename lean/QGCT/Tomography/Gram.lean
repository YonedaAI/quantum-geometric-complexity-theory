module

public import QGCT.Rotor.Replay
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Rank of finite measurement data in any ambient dimension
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

variable {J : Type*} [Fintype J] (x : J → E)

theorem entry (a : J → ℂ) (j : J) :
    ((gram ℂ x).mulVecLin a) j = ⟪x j, Fintype.linearCombination ℂ x a⟫_ℂ := by
  rw [Fintype.linearCombination_apply,inner_sum]
  change (∑ i, (gram ℂ x) j i * a i) = _
  exact sum_congr rfl fun i _ => by rw [gram_apply,inner_smul_right,mul_comm]

theorem kernel :
    LinearMap.ker (gram ℂ x).mulVecLin = LinearMap.ker (Fintype.linearCombination ℂ x) := by
  ext a
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have hh := star_dotProduct_gram_mulVec x a a
    change star a ⬝ᵥ (gram ℂ x).mulVecLin a = _ at hh
    rw [h,dotProduct_zero] at hh
    rw [Fintype.linearCombination_apply]
    exact inner_self_eq_zero.mp hh.symm
  intro h
  funext j
  rw [entry,h,inner_zero_right]
  rfl

theorem gram_rank :
    (gram ℂ x).rank = finrank ℂ (Submodule.span ℂ (Set.range x)) := by
  have hg := (gram ℂ x).mulVecLin.finrank_range_add_finrank_ker
  have hv := (Fintype.linearCombination ℂ x).finrank_range_add_finrank_ker
  rw [kernel,finrank_range_mulVecLin] at hg
  rw [Fintype.range_linearCombination] at hv
  omega

theorem limit [FiniteDimensional ℂ E] : (gram ℂ x).rank ≤ finrank ℂ E := by
  rw [gram_rank]
  exact Submodule.finrank_le _

end QGCT.Tomography
