module

public import QGCT.Contrast.Images

/-!
# Rank and error transfer under signed row and column selection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization Matrix
variable {I J K L : Type} (r : I → K) (s : J → L) (p : I → ℝ)

def read (A : Matrix K L ℝ) : Matrix I J ℝ :=
  .of fun i j => p i * A (r i) (s j)

theorem read_rank [Fintype I] [Fintype J] [Fintype L] (A : Matrix K L ℝ) :
    (read r s p A).rank ≤ A.rank := by
  have hh : read r s p A = Matrix.diagonal p * A.submatrix r s := by
    ext i j
    simp only [diagonal_mul,submatrix_apply,read,Matrix.of_apply]
  rw [hh]
  exact (rank_mul_le_right _ _).trans (rank_submatrix_le_of_finite_width A r s)

variable {p} {b : ℝ}
theorem read_budget (hp : ∀ i, |p i| = 1) {A : Matrix K L ℝ} (ha : Budget A b) :
    Budget (read r s p A) b := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := ha
  refine ⟨S,f,fun i => p i • x (r i),fun j => y (s j),?_,?_,fun j => hy _⟩
  · intro i j
    rw [real_inner_smul_left,hxy]
    rfl
  intro i
  rw [norm_smul,Real.norm_eq_abs,hp,one_mul]
  exact hx _

theorem read_abs (hp : ∀ i, |p i| = 1) (U A : Matrix K L ℝ) (i : I) (j : J) :
    |read r s p U i j - read r s p A i j| = |U (r i) (s j) - A (r i) (s j)| := by
  simp only [read,Matrix.of_apply,←mul_sub,abs_mul,hp,one_mul]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem read_l1 (hp : ∀ i, |p i| = 1) (w : Matrix I J ℝ) (U A : Matrix K L ℝ) :
    l1 w (read r s p U) (read r s p A) = l1 (push r s w) U A := by
  simp only [l1,read_abs r s hp,mean_push]

theorem read_mse (hp : ∀ i, |p i| = 1) (w : Matrix I J ℝ) (U A : Matrix K L ℝ) :
    mse w (read r s p U) (read r s p A) = mse (push r s w) U A := by
  have he (i : I) (j : J) :
      (read r s p U i j - read r s p A i j)^2 = (U (r i) (s j) - A (r i) (s j))^2 := by
    rw [←sq_abs,read_abs r s hp U A,sq_abs]
  simp only [mse,he,mean_push]
end QGCT.Contrast
