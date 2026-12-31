module

public import QGCT.Frames.Marginals
public import QGCT.Frames.Variation

/-!
# Marginals of the two complementary real projections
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

variable {θ : ℝ} {A : Board d}

def widthSq (A : Board d) (i : BitString d) := ∑ j, (A i j)^2

theorem width_total (A : Board d) : (∑ i, widthSq A i) = mass A univ := by
  rw [mass, sum_comm]
  rfl

theorem Tangent.transposed (h : Tangent A θ r) : Tangent Aᵀ θ r := by
  have he : mass Aᵀ univ = mass A univ := by
    simp only [mass, Matrix.transpose_apply]
    rw [sum_comm]
  rwa [Tangent, pairing_transpose, he]

theorem Tangent.width (h : Tangent A θ r) (hr : A.rank ≤ r) (i : BitString d) :
    widthSq A i = θ * row A i := by
  have hp := congrArg (fun X : Board d => X i i) (h.perpendicular hr)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, remainder,
    Matrix.of_apply, sub_mul, sum_sub_distrib, mul_assoc, ← sq, ← mul_sum] at hp
  exact (sub_eq_zero.mp hp).symm

theorem residual_row (A : Board d) (θ : ℝ) (i : BitString d) :
    row (remainder A θ) i = θ*(2:ℝ)^d - row A i := by
  have hh (y) : kernel false i y * remainder A θ i y =
      θ - kernel false i y * A i y := by
    rw [remainder, Matrix.of_apply, mul_sub, mul_left_comm, Walsh.unit, mul_one]
  simp only [row, hh, sum_sub_distrib, sum_const, nsmul_eq_mul, count, mul_comm θ]

theorem remainder_transpose (A : Board d) (θ : ℝ) :
    (remainder A θ)ᵀ = remainder Aᵀ θ := by
  ext x y
  simp only [Matrix.transpose_apply, remainder, Matrix.of_apply]
  rw [symmetric_kernel]

theorem Tangent.residual_width (h : Tangent A θ r) (hr : A.rank ≤ r)
    (i : BitString d) : widthSq (remainder A θ) i = θ * row (remainder A θ) i := by
  have hx (j) : (remainder A θ i j)^2 =
      θ * (kernel false i j * remainder A θ i j) -
      θ * (kernel false i j * A i j) + (A i j)^2 := by
    rw [remainder, Matrix.of_apply]
    ring
  unfold widthSq
  simp only [hx, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hw := h.width hr i
  unfold widthSq row at *
  linarith only [hw]

/-- Equal correlation and equal squared norm on every row. -/
structure Regular (A : Board d) (θ : ℝ) (r : ℕ) : Prop where
  corr : ∀ i, row A i = θ*r
  width : ∀ i, widthSq A i = θ^2*r

theorem regularity (ha : A.rank ≤ r) (hb : Budget A B)
    (hp : B * Real.sqrt (2^d) = θ*r)
    (hz : pairing A false univ = (2:ℝ)^d * (B * Real.sqrt (2^d)))
    (ht : Tangent A θ r) : Regular A θ r := by
  have he (i) := (uniform_row hb hz i).trans hp
  exact ⟨he, fun i => by rw [ht.width ha, he]; ring⟩

theorem Regular.residual (h : Regular A θ r) (ht : Tangent A θ r)
    (ha : A.rank ≤ r) (hr : r+m = 2^d) : Regular (remainder A θ) θ m := by
  have hn : (r:ℝ)+m = 2^d := by exact_mod_cast hr
  have he (i) : row (remainder A θ) i = θ*m := by
    rw [residual_row, h.corr, ← hn]
    ring
  exact ⟨he, fun i => by rw [ht.residual_width ha, he]; ring⟩
end QGCT.Frames
