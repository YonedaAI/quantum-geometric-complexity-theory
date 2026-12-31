module

public import QGCT.Frames.Balance

/-!
# Optimality under all row shears and the complementary rank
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

def remainder (A : Board d) (θ : ℝ) : Board d :=
  Matrix.of fun i j => θ*kernel false i j - A i j

def shear (A : Board d) (i j : BitString d) (t : ℝ) : Board d :=
  (1 + Matrix.single i j t) * A

theorem shear_apply (A : Board d) (i j x y : BitString d) (t : ℝ) :
    shear A i j t x y = A x y + if x = i then t*A j y else 0 := by
  rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  by_cases h : x = i
  · subst x
    simp only [single_mul_apply_same, ite_true]
  rw [single_mul_apply_of_ne _ _ _ _ _ h, ite_eq_right h]

def score (A : Board d) (θ : ℝ) (i : BitString d) :=
  ∑ y, (2*θ*kernel false i y*A i y - (A i y)^2)

theorem score_total (A : Board d) (θ : ℝ) :
    (∑ i, score A θ i) = 2*θ*pairing A false univ - mass A univ := by
  unfold mass
  rw [sum_comm]
  simp only [score, pairing, sum_sub_distrib, mul_sum, mul_assoc]

theorem variation (A : Board d) (i j : BitString d) (θ t : ℝ) :
    (∑ x, score (shear A i j t) θ x) = (∑ x, score A θ x) +
      (2*t*(remainder A θ * Aᵀ) i j - t^2 * ∑ y, (A j y)^2) := by
  let z := 2*t*(remainder A θ * Aᵀ) i j - t^2 * ∑ y, (A j y)^2
  have h (x) : score (shear A i j t) θ x = score A θ x + if x = i then z else 0 := by
    by_cases hx : x = i
    · subst x
      simp only [z, score, shear_apply, ite_true, Matrix.mul_apply, remainder, Matrix.of_apply,
        Matrix.transpose_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    simp only [score, shear_apply, ite_eq_right hx, add_zero]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, z]

theorem vanishing {x y : ℝ} (hy : 0 ≤ y) (h : ∀ t : ℝ, 2*t*x ≤ t^2*y) : x = 0 := by
  have hp : 0 < y+1 := by positivity
  have ht := h (x/(y+1))
  field_simp at ht
  have hz : x^2 ≤ 0 := by linarith only [ht, mul_nonneg (sq_nonneg x) hy, sq_nonneg x]
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))

theorem Tangent.perpendicular (h : Tangent A θ r) (hr : A.rank ≤ r) :
    remainder A θ * Aᵀ = 0 := by
  ext i j
  change _ = (0:ℝ)
  apply vanishing (y:=∑ y, (A j y)^2) (by positivity)
  intro t
  have hs := le_support (shear A i j t) θ ((rank_mul_le_right _ A).trans hr)
  have he := variation A i j θ t
  rw [score_total, score_total] at he
  unfold Tangent at h
  linarith only [he,h,hs]

theorem Tangent.complement (h : Tangent A θ r) (ht : 0 < θ) (hr : A.rank ≤ r) :
    (remainder A θ).rank + r ≤ 2^d := by
  have hs := rank_add_rank_le_card_of_mul_eq_zero (h.perpendicular hr)
  rw [rank_transpose, h.full ht hr] at hs
  simpa [BitString, Fintype.card_fun] using hs
end QGCT.Frames
