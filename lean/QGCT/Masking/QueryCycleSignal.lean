module

public import QGCT.Masking.QueryCycleFactorial

/-!
# Suppressing the critical error using the factorial multiplicity

For l repeated pairs, at most half the available shifts are used.
The falling factorial counts choices of those shifts. Once l!
dominates 2^(n+l) the contraction resolves the critical error.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n l c t k : ℕ} {w : ℝ}

theorem enough_pairs (h : 2*l ≤ 2^n) (hl : 2^(n+l) ≤ l.factorial) :
    (2^n)^(l+1) ≤ (2^n:ℕ).descFactorial l * l.factorial := by
  let d := 2^n+1-l
  have he : 2^n ≤ 2*d := by unfold d; omega
  calc
    (2^n)^(l+1) = (2^n)^l*2^n := pow_succ _ _
    _ ≤ (2*d)^l*2^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)
    _ = d^l * 2^(n+l) := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_sub_le_descFactorial ..) hl

theorem critical_error (ht : 0 < t) (hw : w^2 ≤ (2:ℝ)^c) :
    (w^n/2)^(2*t) + 1/2 ≤ ((2:ℝ)^n)^(c*t) := by
  have he : (w^n)^(2*t) ≤ ((2:ℝ)^n)^(c*t) := by
    have hh := pow_le_pow_left₀ (by positivity) hw (n*t)
    simp only [← pow_mul,mul_left_comm n 2 t,mul_left_comm n c t] at hh ⊢
    exact hh
  have hu : (w^n/2)^(2*t) ≤ ((2:ℝ)^n)^(c*t)/2 := by
    rw [div_pow]
    exact div_le_div₀ (by positivity) he (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have hh : 1 ≤ ((2:ℝ)^n)^(c*t) := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [hu,hh]

theorem signal_factorial (ht : 0 < t) (hw : w^2 ≤ (2:ℝ)^c)
    (h : c*t = l+1) (hN : 2*l ≤ 2^n) (hl : 2^(n+l) ≤ l.factorial) :
    Signal n 2 (2*(c*t)) k ((w^n/2)^(2*t)) := by
  rw [show 2*(c*t) = 2+(l+l) by omega]
  intro f a m z
  apply le_trans _ (energy_factorial a f z l)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (critical_error (n := n) ht hw).trans
  rw [h]
  exact_mod_cast enough_pairs hN hl

end Coherent.Cycles

end QGCT.Masking
