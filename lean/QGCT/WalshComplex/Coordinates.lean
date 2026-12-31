module

public import QGCT.Frames.Criterion
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex column coordinates with an exact real energy ledger
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.WalshComplex

open Cslib QGCT.Walsh Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d r : ℕ} {B θ a : ℝ} {I J S : Type} [Fintype S]

abbrev Space (S : Type) := EuclideanSpace ℂ S

def Budget (A : Matrix I J ℂ) (B : ℝ) :=
  ∃ (S : Type) (_ : Fintype S) (u : I → Space S) (v : J → Space S),
    (∀ i j, ⟪u i,v j⟫_ℂ = A i j) ∧ (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)

theorem coordinates [Fintype I] (A : Matrix I J ℂ) :
    ∃ (r : ℕ) (x : I → Space (Fin r)) (y : J → Space (Fin r)),
      (∀ i j, ⟪x i,y j⟫_ℂ = A i j) ∧ (∑ i, ‖x i‖^2) = A.rank ∧
        ∀ j, ‖y j‖^2 = ∑ i, ‖A i j‖^2 := by
  let e : (I → ℂ) ≃ₗ[ℂ] Space I := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm
  let W := Submodule.span ℂ (Set.range A.col)
  let V := W.map e.toLinearMap
  let b := stdOrthonormalBasis ℂ V
  let w (j : J) : V := ⟨e (A.col j), Submodule.mem_map.mpr
    ⟨A.col j, Submodule.subset_span (Set.mem_range_self _),rfl⟩⟩
  let x (i : I) : Space (Fin (finrank ℂ V)) := WithLp.toLp 2 (fun a => conj ((b a).val i))
  let y (j : J) := b.repr (w j)
  refine ⟨finrank ℂ V, x, y, ?_, ?_, ?_⟩
  · intro i j
    let f : V →ₗ[ℂ] ℂ :=
      (LinearMap.proj i).comp (e.symm.toLinearMap.comp V.subtype)
    have h := congrArg f (b.sum_repr (w j))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [PiLp.inner_apply]
    refine Eq.trans ?_ h
    refine sum_congr rfl fun k _ => ?_
    change ⟪conj ((b k).val i), (y j) k⟫_ℂ = (y j) k * (b k).val i
    rw [RCLike.inner_apply, Complex.conj_conj]
  · simp only [x, EuclideanSpace.norm_sq_eq, Complex.norm_conj]
    rw [sum_comm]
    have h (k : Fin (finrank ℂ V)) : ∑ i, ‖(b k).val i‖^2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.norm_eq_one]
      norm_num
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (e.finrank_map_eq W).trans A.finrank_span_range_col
  intro j
  rw [show y j = b.repr (w j) from rfl, LinearIsometryEquiv.norm_map,
    ← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
  rfl

theorem real_pair {A : Matrix I J ℂ} {u : I → Space S} {v : J → Space S}
    (h : ∀ i j, ⟪u i,v j⟫_ℂ = A i j) (i : I) (j : J) :
    ⟪u i,v j⟫_ℝ = (A i j).re := by
  rw [← h, PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact sum_congr rfl fun _ _ => rfl
end QGCT.WalshComplex
