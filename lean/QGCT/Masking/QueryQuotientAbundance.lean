module

public import QGCT.Masking.QueryQuotientBall

/-!
# Quantitative packing on both sides of the precision barrier

The radius grows exponentially for every strict violation of the
base inequalities. The entire ball passes at all polynomially many
requested orders, using a shared inexpensive reference.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

variable {α a b v' : ℝ} {D : ℕ → ℕ}

def Abundant (α : ℝ) (D : ℕ → ℕ) (c : ℕ) (a b : ℝ) :=
  ∃ S, PolynomiallyBounded S ∧ ∀ᶠ n in atTop,
    Large n (width α n) (D n) c (S n) ⌊a^n⌋₊ (1/b^n)

theorem abundant_ambient (hl : α ≤ 1) (ha : 1 < a) (ha' : a < 2)
    (hb : 0 < b) (he : a*b < 2) (hd : PolynomiallyBounded D) (c : ℕ) :
    Abundant α D (c+1) a b := by
  refine ⟨fun _ => 1,by fun_prop,?_⟩
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun j => (c+1)*2*D j)
    by fun_prop) (by positivity : 0 < a*b) he] with n hn
  have hw := Nat.floor_le (by positivity : 0 ≤ a^n)
  apply Large.ambient (within hl n)
  · exact_mod_cast hw.trans (pow_le_pow_left₀ (by positivity) ha'.le _)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc]
  rw [mul_pow] at hn
  push_cast at hn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (by positivity))
    (by positivity)).trans hn

theorem room_radius (ha : 0 < α) (hp : 1 < a) (hr : a^2 < 2^α) :
    ∀ᶠ n in atTop, (⌊a^n⌋₊:ℝ) ≤ Oscillation.scale (width α n) 1 := by
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop)
    (by positivity : 0 < a^2) hr] with n hn
  apply (Nat.floor_le (by positivity : 0 ≤ a^n)).trans
  apply le_of_sq_le_sq _ (Oscillation.scale_pos _ _).le
  rw [Oscillation.scale_one_sq,Dense.swapped]
  have hh := (rate_bounds ha 0 n).2
  norm_num [rate] at hh hn
  linarith only [hn,hh]

theorem gap_radius (ha : 0 < α) (hp : 1 < a) (hb : 0 < b)
    (he : a^2*b^2 < rate α c) (hd : PolynomiallyBounded D) :
    ∀ᶠ n in atTop, ((D n:ℝ)*⌊a^n⌋₊)^2 ≤
      (1/b^n)^2*((2:ℝ)^width α n)^(c+1) := by
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun j => (D j)^2 * 2^(c+1))
    by fun_prop) (by positivity : 0 < a^2*b^2) he] with n hn
  rw [mul_pow (a^2),← Dense.swapped a,← Dense.swapped b] at hn
  push_cast at hn
  have hh := hn.trans (rate_bounds ha c n).2
  have hw := Nat.floor_le (by positivity : 0 ≤ a^n)
  rw [mul_pow,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (by positivity : 0 ≤ (D n:ℝ)^2)) (by positivity)).trans
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(c+1))
  exact le_trans (le_of_eq (by ring)) hh

theorem abundant_quotient (ha : 0 < α) (hl : α ≤ 1) (hp : 1 < a) (hb : 0 < b)
    (hr : a^2 < 2^α) (he : a^2*b^2 < rate α (c+1)) (hd : PolynomiallyBounded D) :
    Abundant α D (c+1) a b := by
  have hm := (linear_width hl).poly
  refine ⟨fun n => allowance n (width α n) (D n),?_,?_⟩
  · unfold allowance Oscillation.cost evalCost stepCost
    fun_prop
  have hw : PolynomiallyBounded (fun n => Oscillation.weight (width α n) (D n) c) := by
    unfold Oscillation.weight Oscillation.mass
    fun_prop
  filter_upwards [room_radius ha hp hr,gap_radius ha hp hb he hw] with n hn hh
  exact Large.quotient (within hl n) hn (by positivity) hh

end Coherent.Quotients

end QGCT.Masking
