module

public import QGCT.Walsh.Frontier

/-!
# Orthogonal modes with constant diagonal in both coordinate systems
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

/-- The columns have squared norm `2^d`. Dividing both arrays by the
square root of this number gives an isometry and its Walsh transform. -/
structure Flat (d : ℕ) (ι : Type) [Fintype ι] where
  u : ι → BitString d → ℝ
  v : ι → BitString d → ℝ
  first : ∀ x, (∑ i, (u i x)^2) = Fintype.card ι
  second : ∀ y, (∑ i, (v i y)^2) = Fintype.card ι
  dot : ∀ i j, (∑ y, v i y * v j y) = if i = j then (2:ℝ)^d else 0
  change : ∀ i x, (∑ y, kernel false x y * v i y) = Real.sqrt (2^d) * u i x

namespace Flat
variable (F : Flat d ι)

def board (a : ℝ) : Board d :=
  Matrix.of fun x y => ∑ i, a * F.u i x * F.v i y

theorem rank (a : ℝ) : (F.board a).rank ≤ Fintype.card ι := by
  let U : Matrix (BitString d) ι ℝ := Matrix.of fun x i => a * F.u i x
  let V : Matrix ι (BitString d) ℝ := Matrix.of F.v
  have he : F.board a = U * V := by
    ext x y
    simp only [board, U, V, Matrix.of_apply, Matrix.mul_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans U.rank_le_card_width

def scale (a : ℝ) (f : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.sqrt a * f i

theorem scale_sq (ha : 0 ≤ a) (f : ι → ℝ) :
    ‖scale a f‖^2 = a * ∑ i, (f i)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [scale, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ha, mul_sum]

theorem budget (ha : 0 ≤ a) (hb : a * Fintype.card ι ≤ B) : Budget (F.board a) B := by
  refine ⟨ι, inferInstance, fun x => scale a (fun i => F.u i x),
    fun y => scale a (fun i => F.v i y), ?_, ?_, ?_⟩
  · intro x y
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Real.inner_apply, scale, WithLp.ofLp_toLp]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt ha]
    ring
  · intro x
    rwa [scale_sq ha, F.first]
  intro y
  rwa [scale_sq ha, F.second]

theorem project (a : ℝ) (x : BitString d) (j : ι) :
    ∑ y, F.board a x y * F.v j y =
      a * F.u j x * (2:ℝ)^d := by
  simp only [board, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, F.dot, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

end Flat
end QGCT.Frames
