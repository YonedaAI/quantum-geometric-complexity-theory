module

public import QGCT.Masking.QueryVectorEffect

/-!
# Sensitivity to all Boolean functions jointly supported on a marked set
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable (R : Reader I n j c) (F G : BitString n → BitString j)
    {S : Finset (BitString n)} {test : (I → Bool) → Bool}

theorem Reader.sign_abs (test : (I → Bool) → Bool) :
    |R.observed F (sign ∘ test)| ≤ ((2:ℝ)^n)^c := by
  have hh (x : Bool) : |sign x|=1 := by cases x <;> norm_num [sign]
  apply (abs_sum_le_sum_abs ..).trans
  simp only [Function.comp_apply,hh,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl

theorem Reader.row_bound (ht : R.Supports S test) (a : Fin c → BitString n) :
    |sign (test (R.row F a)) - sign (test (R.row G a))| ≤ 2*collisions F G S a := by
  rcases R.coupling F G S a with hh|hh
  · rw [ht _ _ hh,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (collision_nonneg ..)
  have he (x y : Bool) : |sign x - sign y| ≤ 2 := by cases x <;> cases y <;> norm_num [sign]
  exact (he ..).trans (by simpa using hh)

theorem Reader.sign_bound (ht : R.Supports S test) :
    |R.observed F (sign ∘ test) - R.observed G (sign ∘ test)| ≤
      2*c*(#S:ℝ)*edits F G/2^n * (2^n)^c := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),Reader.observed,Reader.observed,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => R.row_bound F G ht _)) (by positivity : 0≤(2:ℝ)^n)).trans
  rw [← mul_sum,mul_assoc,collision_sum]
  exact le_of_eq (by ring)

theorem Reader.power_bound (ht : R.Supports S test) (d : ℕ) :
    |R.observed F (sign ∘ test) ^ d - R.observed G (sign ∘ test) ^ d| / ((2^n)^c)^d ≤
      2*c*(#S:ℝ)*d*edits F G/2^n := by
  cases d with
  | zero => simp
  | succ d =>
    rw [div_le_iff₀ (by positivity)]
    apply (Oscillation.power_difference (R.sign_abs F test) (R.sign_abs G test) d).trans
    apply (mul_le_mul_of_nonneg_left (R.sign_bound F G ht) (by positivity :
      (0:ℝ) ≤ (d+1:ℝ)*(((2:ℝ)^n)^c)^d)).trans
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
