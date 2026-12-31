module

public import QGCT.Contrast.Averages
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The half-step grid and the sign of its sine kernel
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ}

def gap (n : ℕ) := π / n
def angle (n : ℕ) (t : ℝ) := (t+1/2)*gap n
def θ (i j : Fin n) := angle n ((i.val:ℝ)-j.val)
def mode (k : ℕ) (x : ℝ) := (2*(k:ℝ)+1)*x
def rot (i j : Fin n) := (n:ℝ)⁻¹ / sin (θ i j)
def sign (i j : Fin n) : ℝ := if j ≤ i then 1 else -1

theorem size_pos (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n

theorem period (n : ℕ) [NeZero n] : (n:ℝ)*gap n = π := by
  have hn : (n:ℝ) ≠ 0 := (size_pos n).ne'
  rw [gap,mul_div_cancel₀ _ hn]

theorem gap_pos (n : ℕ) [NeZero n] : 0 < gap n := div_pos pi_pos (size_pos n)

theorem step_bound [NeZero n] {x : ℝ} (hl : 0 < x) (hr : x < n) :
    0 < sin (x * gap n) := by
  refine sin_pos_of_pos_of_lt_pi (mul_pos hl (gap_pos n)) ?_
  exact (mul_lt_mul_of_pos_right hr (gap_pos n)).trans_eq (period n)

theorem lower [NeZero n] {i j : Fin n} (hi : j ≤ i) : 0 < sin (θ i j) := by
  have h : (j.val:ℝ) ≤ i.val := by exact_mod_cast hi
  have hu : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact step_bound (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℝ) j.val)])

theorem upper [NeZero n] {i j : Fin n} (hi : i < j) : sin (θ i j) < 0 := by
  have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hi
  have hu : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have hn : 0 < sin (-θ i j) := by
    rw [θ,angle,←neg_mul]
    exact step_bound (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℝ) i.val)])
  rwa [sin_neg, neg_pos] at hn

theorem sin_ne [NeZero n] (i j : Fin n) : sin (θ i j) ≠ 0 := by
  rcases le_or_gt j i with h|h
  · exact (lower h).ne'
  exact (upper h).ne

theorem signed [NeZero n] (i j : Fin n) : rot i j * sign i j = |rot i j| := by
  unfold sign rot
  split
  · next h => rw [mul_one,abs_of_pos (div_pos (inv_pos.mpr (size_pos n)) (lower h))]
  next h =>
    rw [mul_neg_one,abs_of_neg (div_neg_of_pos_of_neg (inv_pos.mpr (size_pos n)) (upper (lt_of_not_ge h)))]

theorem sep [NeZero n] {i j : Fin n} (h : i < j) :
    0 < sin (((j.val:ℝ)-i.val)*gap n) := by
  have hl : (i.val:ℝ) < j.val := by exact_mod_cast h
  have hr : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  exact step_bound (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℝ) i.val)])
end QGCT.Contrast
