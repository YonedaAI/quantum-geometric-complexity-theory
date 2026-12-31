module

public import QGCT.Masking.QuerySparseTransfer

/-!
# Independent products of contractions between coordinate spaces

The norm estimate follows by applying each contraction to one
coordinate at a time. Domains and codomains need not agree.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Fingerprint
open Coherent.Dense (mask mask_char mask_size Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B r : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

abbrev Coord (I : Type) := EuclideanSpace ℂ I

def outer (x : Coord I) (y : Coord J) : Coord (I × J) :=
  WithLp.toLp 2 fun ij => x ij.1 * y ij.2

theorem outer_norm (x : Coord I) (y : Coord J) :
    ‖outer x y‖^2 = ‖x‖^2 * ‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,outer,Fintype.sum_prod_type,norm_mul,mul_pow,sum_mul_sum]

def slice (x : Coord (I × J)) (i : I) : Coord J := WithLp.toLp 2 fun j => x (i,j)

def column (x : Coord (I × J)) (j : J) : Coord I := WithLp.toLp 2 fun i => x (i,j)

theorem slice_norm (x : Coord (I × J)) : ‖x‖ ^ 2 = ∑ i, ‖slice x i‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,slice,Fintype.sum_prod_type]

theorem column_norm (x : Coord (I × J)) : ‖x‖ ^ 2 = ∑ j, ‖column x j‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,column,Fintype.sum_prod_type_right]

def onRows (I : Type) [Fintype I] (T : Coord J →ₗ[ℂ] Coord L) :
    Coord (I × J) →ₗ[ℂ] Coord (I × L) where
  toFun x := WithLp.toLp 2 fun il => T (slice x il.1) il.2
  map_add' x y := by
    have he (i : I) : slice (x+y) i = slice x i + slice y i := rfl
    simp only [he,map_add]
    rfl
  map_smul' a x := by
    have he (i : I) : slice (a • x) i = a • slice x i := rfl
    simp only [he,map_smul]
    rfl

def onCols (J : Type) [Fintype J] (T : Coord I →ₗ[ℂ] Coord K) :
    Coord (I × J) →ₗ[ℂ] Coord (K × J) where
  toFun x := WithLp.toLp 2 fun kj => T (column x kj.2) kj.1
  map_add' x y := by
    have he (j : J) : column (x+y) j = column x j + column y j := rfl
    simp only [he,map_add]
    rfl
  map_smul' a x := by
    have he (j : J) : column (a • x) j = a • column x j := rfl
    simp only [he,map_smul]
    rfl

def tensor (S : Coord I →ₗ[ℂ] Coord K) (T : Coord J →ₗ[ℂ] Coord L) :
    Coord (I × J) →ₗ[ℂ] Coord (K × L) := onCols L S ∘ₗ onRows I T

theorem tensor_bound {S : Coord I →ₗ[ℂ] Coord K} {T : Coord J →ₗ[ℂ] Coord L}
    (hs : ∀ x, ‖S x‖^2 ≤ ‖x‖^2) (ht : ∀ y, ‖T y‖^2 ≤ ‖y‖^2) (z : Coord (I × J)) :
    ‖tensor S T z‖^2 ≤ ‖z‖^2 := by
  refine le_trans (b := ‖onRows I T z‖^2) ?_ ?_
  · rw [column_norm,column_norm (onRows I T z)]
    exact sum_le_sum fun j _ => hs (column (onRows I T z) j)
  rw [slice_norm,slice_norm z]
  exact sum_le_sum fun i _ => ht (slice z i)

omit [Fintype J] [Fintype K] in
theorem tensor_outer (S : Coord I →ₗ[ℂ] Coord K) (T : Coord J →ₗ[ℂ] Coord L)
    (x : Coord I) (y : Coord J) : tensor S T (outer x y) = outer (S x) (T y) := by
  have hr : onRows I T (outer x y) = outer x (T y) := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    change T (x i • y) j = _
    rw [map_smul]
    rfl
  rw [tensor,LinearMap.comp_apply,hr]
  apply PiLp.ext
  rintro ⟨i,j⟩
  have he : column (outer x (T y)) j = T y j • x := by
    apply PiLp.ext
    intro i
    exact mul_comm _ _
  change S (column (outer x (T y)) j) i = _
  rw [he,map_smul]
  exact mul_comm _ _

end Coherent.Sparsify

end QGCT.Masking
