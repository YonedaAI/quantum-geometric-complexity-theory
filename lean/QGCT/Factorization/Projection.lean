module

public import QGCT.Factorization.Bound
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Factor through the column span and account for the squared norms exactly
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {I J : Type*} [Fintype I]

abbrev Vectors (I : Type*) := EuclideanSpace ℝ I

theorem coordinates (A : Matrix I J ℝ) :
    ∃ (r : ℕ) (x : I → Vectors (Fin r)) (y : J → Vectors (Fin r)),
      (∀ i j, ⟪x i,y j⟫ = A i j) ∧ (∑ i, ‖x i‖^2) = A.rank ∧
        ∀ j, ‖y j‖^2 = ∑ i, (A i j)^2 := by
  let e : (I → ℝ) ≃ₗ[ℝ] Vectors I := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let W := Submodule.span ℝ (Set.range A.col)
  let V := W.map e.toLinearMap
  let b := stdOrthonormalBasis ℝ V
  let w (j : J) : V := ⟨e (A.col j), Submodule.mem_map.mpr
    ⟨A.col j, Submodule.subset_span (Set.mem_range_self _),rfl⟩⟩
  let x (i : I) : Vectors (Fin (finrank ℝ V)) := WithLp.toLp 2 (fun a => (b a).val i)
  let y (j : J) := b.repr (w j)
  refine ⟨finrank ℝ V,x,y,?_,?_,?_⟩
  · intro i j
    let f : V →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (e.symm.toLinearMap.comp V.subtype)
    have h := congrArg f (b.sum_repr (w j))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [PiLp.inner_apply]
    refine Eq.trans ?_ h
    refine sum_congr rfl (fun a _ => ?_)
    rw [Real.inner_apply,mul_comm]
    rfl
  · simp only [x,EuclideanSpace.norm_sq_eq]
    rw [sum_comm]
    have h (a : Fin (finrank ℝ V)) : ∑ i, ‖(b a).val i‖^2 = 1 := by
      rw [←EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.norm_eq_one]
      norm_num
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast (e.finrank_map_eq W).trans A.finrank_span_range_col
  intro j
  rw [show y j = b.repr (w j) from rfl,LinearIsometryEquiv.norm_map,
    ← Submodule.norm_coe,EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  rfl
end QGCT.Factorization
