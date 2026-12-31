module

public import QGCT.Frames.Marginals
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Integer obstruction to a perfectly regular Walsh row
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

theorem minor_zero (ha : A.rank ≤ 1) (i j x y : BitString d) :
    A i j * A x y = A i y * A x j := by
  let M := A.submatrix ![i,x] ![j,y]
  have h : M.rank ≤ 1 := by
    have hs : A.eRank ≠ ⊤ := ne_of_lt (lt_of_le_of_lt A.eRank_le_card_width
      (ENat.card_lt_top.mpr inferInstance))
    exact (A.rank_submatrix_le _ _ hs).trans ha
  have hz : M.det = 0 := by
    by_contra hn
    rw [M.rank_of_isUnit ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hn)),
      Fintype.card_fin] at h
    omega
  rw [Matrix.det_fin_two] at hz
  exact sub_eq_zero.mp hz

theorem minor_energy (ha : A.rank ≤ 1) (i j : BitString d) :
    (A i j)^2 * mass A univ = (∑ y, (A i y)^2) * (∑ x, (A x j)^2) := by
  simp only [mass, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← mul_pow, ← mul_pow, minor_zero ha]

theorem root_irrational (hd : Odd d) : Irrational (Real.sqrt ((2:ℝ)^d)) := by
  obtain ⟨j, he⟩ := hd
  rw [he, two_mul, size_root]
  have h := irrational_sqrt_two.mul_natCast (show (2:ℕ)^j ≠ 0 by positivity)
  simpa using h

theorem integral (x : ℝ) (h : x^2 = 1) : ∃ z : ℤ, x = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = (1:ℝ)^2 by rw [h, one_pow]) with e|e
  · exact ⟨1, by simpa using e⟩
  exact ⟨-1, by simpa using e⟩

theorem forbid (hd : Odd d) (ht : 0 < θ) (i : BitString d)
    (hc : row A i = θ) (he : ∀ j, (2:ℝ)^d * (A i j)^2 = θ^2) : False := by
  let s := Real.sqrt ((2:ℝ)^d)
  have hz (j) : ∃ z : ℤ, s * (kernel false i j * A i j) / θ = z := by
    apply integral
    rw [div_pow, mul_pow, mul_pow, show (kernel false i j)^2 = 1 by rw [sq, Walsh.unit],
      one_mul, show s^2 = 2^d from Real.sq_sqrt (by positivity), he,
      div_self (by positivity)]
  choose z hz using hz
  apply (root_irrational hd).ne_int (∑ j, z j)
  rw [Int.cast_sum]
  simp only [← hz, ← sum_div, ← mul_sum]
  unfold row at hc
  rw [hc, mul_div_cancel_right₀ _ ht.ne']
end QGCT.Frames
