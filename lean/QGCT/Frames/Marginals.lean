module

public import QGCT.Frames.Balance

/-!
# Exact row and column correlations from saturation of the Euclidean price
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

def row (A : Board d) (x : BitString d) :=
  ∑ y, kernel false x y * A x y

theorem total (A : Board d) : ∑ x, row A x = pairing A false univ := rfl

def weighted (A : Board d) (w : BitString d → ℝ) : Board d :=
  Matrix.of fun x y => w x * A x y

theorem correlation (A : Board d) (w : BitString d → ℝ) :
    pairing (weighted A w) false univ = ∑ i, w i * row A i := by
  simp only [pairing, weighted, Matrix.of_apply, row, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem square_bound (hb : Budget A B) (w : BitString d → ℝ) :
    (∑ i, w i * row A i)^2 ≤
      (∑ i, (w i)^2) * ((2:ℝ)^d * (B * Real.sqrt (2^d))^2) := by
  have hp := nonnegative hb
  obtain ⟨S, _, u, v, h, hu, hv⟩ := hb
  have hh (i j) : ⟪w i • u i, v j⟫ = weighted A w i j := by
    rw [real_inner_smul_left, h]
    rfl
  have hx : (∑ i, ‖w i • u i‖^2) ≤ ∑ i, (w i)^2 * B := by
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _)
  have hy : (∑ i, ‖v i‖^2) ≤ (2:ℝ)^d*B := by
    have hz := sum_le_sum (s:=univ) (fun i _ => hv i)
    rwa [sum_const, nsmul_eq_mul, count] at hz
  rw [← correlation]
  apply (certificate hh false univ).trans
  apply (mul_le_mul hx (mul_le_mul_of_nonneg_left hy (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [← sum_mul, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem row_square (hb : Budget A B) :
    (∑ i, (row A i)^2) ≤ (2:ℝ)^d * (B * Real.sqrt (2^d))^2 := by
  have hh := square_bound hb (row A)
  simp only [← sq] at hh
  by_contra! h
  have hp := mul_lt_mul_of_pos_left h (lt_of_le_of_lt (by positivity) h)
  exact hp.not_ge (by simpa only [sq] using hh)

theorem uniform_row (hb : Budget A B) (hz : pairing A false univ =
    (2:ℝ)^d * (B * Real.sqrt (2^d))) (i : BitString d) :
    row A i = B * Real.sqrt (2^d) := by
  let c := B * Real.sqrt ((2:ℝ)^d)
  have he : ∑ x, (row A x - c)^2 = 0 := by
    apply le_antisymm _ (by positivity)
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, total, hz,
      sum_const, nsmul_eq_mul, count]
    unfold c
    linarith only [row_square hb]
  have h := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (row A x - c))).mp he i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem price_transpose (hb : Budget A B) : Budget Aᵀ B := by
  obtain ⟨S, _, u, v, h, hu, hv⟩ := hb
  exact ⟨S, inferInstance, v, u, fun i j => (real_inner_comm ..).trans (h j i), hv, hu⟩

theorem pairing_transpose (A : Board d) : pairing Aᵀ false univ = pairing A false univ := by
  unfold pairing
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [symmetric_kernel, Matrix.transpose_apply]
end QGCT.Frames
