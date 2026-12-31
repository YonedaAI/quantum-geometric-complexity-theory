module

public import QGCT.Agreement.Absolute
public import Mathlib.Algebra.Order.Chebyshev

/-!
# A linear lower bound on the average absolute signal in a cell
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

theorem tangent {B k X Y : ℝ} (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : X^2 ≤ 3*k*Y^2) : 3 * B^2 * X ≤ 3*k*X + 2*B^3*Y := by
  by_cases hk : B^2 ≤ k
  · linarith [mul_le_mul_of_nonneg_right hk hX,show 0 ≤ B^3*Y by positivity]
  have ha : 0 ≤ (B^2 - 3*k)^2 * (4*B^2 - 3*k) * Y^2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [sq_nonneg B])) (sq_nonneg _)
  have hh : (3*(B^2-k)*X)^2 ≤ (2*B^3*Y)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (3*(B^2-k))),ha]
  have hl : 3*(B^2-k)*X ≤ 2*B^3*Y :=
    (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity)))
  linarith

def part (P : I → BitString k) (y : BitString k) : Finset I := univ.filter fun i => P i = y

def cut (P : I → BitString k) (v : I → ℝ) (y : BitString k) (i : I) : ℝ :=
  if P i = y then v i else 0

def weight (P : I → BitString k) (v : I → ℝ) (y : BitString k) :=
  ∑ i ∈ part P y, |v i|

theorem energy_cut (P : I → BitString k) (v : I → ℝ) (y : BitString k) :
    energy (cut P v y) = ∑ i ∈ part P y, |v i| ^ 2 := by
  simp [part,cut,energy,sum_filter,ite_pow]

theorem cell {e : I → BitString n} (he : PairCode e) (P : I → BitString k)
    (v : I → ℝ) (y : BitString k) {B : ℝ} (hB : 0 ≤ B) :
    let K := (Fintype.card (BitString n):ℝ)
    3 * B^2 * K * weight P v y ≤
      3*K*(#(part P y) * weight P v y) + 2 * B^3 * absolute e (cut P v y) := by
  intro K
  have hw : 0 ≤ weight P v y := sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 < K := mass_pos n
  have h₁ : weight P v y ^ 2 ≤ #(part P y) * energy (cut P v y) := by
    rw [energy_cut]
    exact sq_sum_le_card_mul_sum_sq (s := part P y) (f := fun i => |v i|)
  have h₂ := average_lower he (cut P v y)
  have h₃ : (K * weight P v y)^2 ≤ 3 * #(part P y) * absolute e (cut P v y)^2 := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg K))
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) #(part P y))]
  linarith only [tangent hB (mul_nonneg hK.le hw) (absolute_nonneg _) h₃]
end QGCT.Agreement
