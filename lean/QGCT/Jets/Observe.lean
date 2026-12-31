module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sampling a family of scalar observations

A separating family on a finite-dimensional space contains a square
nonsingular subfamily. No restriction on the size of the sample set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Jets


open Module

variable {d : ℕ} {ι : Type*}

theorem observe (v : ι → Fin d → ℝ)
    (h : ∀ c : Fin d → ℝ, (∀ i, ∑ j, c j * v i j = 0) → c = 0) :
    ∃ t : Fin d → ι, (Matrix.of (fun i j => v (t i) j)).det ≠ 0 := by
  let e := Pi.basisFun ℝ (Fin d)
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    by_contra hh
    obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_of_le_not_ge le_top hh) inferInstance
    have hrep (u : Fin d → ℝ) : f u = ∑ j, f (e j) * u j := by
      conv_lhs => rw [← e.sum_repr u]
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm,Pi.basisFun_repr,e]
    have hz : (fun j => f (e j)) = 0 := by
      apply h
      intro i
      rw [← hrep,← Submodule.mem_bot ℝ,← he]
      exact ⟨v i,Submodule.subset_span (Set.mem_range_self i),rfl⟩
    apply hf
    apply LinearMap.ext
    intro u
    rw [hrep]
    simp [show ∀ j, f (e j) = 0 from fun j => congrFun hz j]
  let b := Basis.ofSpan hs
  let a := b.indexEquiv e
  have hp (i : Fin d) : ∃ j, v j = (b.reindex a) i := by
    rw [Basis.coe_reindex]
    exact Basis.ofSpan_subset hs (Set.mem_range_self _)
  choose t ht using hp
  refine ⟨t,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ?_))⟩
  change LinearIndependent ℝ (fun i => v (t i))
  simp_rw [ht]
  exact (b.reindex a).linearIndependent

end QGCT.Jets
