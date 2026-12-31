module

public import QGCT.Masking.QueryCycleLift

/-!
# Resolving the lifted energy scale

Below the critical exponential growth rate, a fixed auxiliary power
suffices. At the critical rate the same even-power argument uses a
power linear in the width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

variable {n c t k : ℕ} {w δ : ℝ}

def Room (n c t : ℕ) (δ : ℝ) :=
  2*(δ/2)^(2*t)*2^n ≤ ((2:ℝ)^n)^(c*t)

theorem Room.signal (h : Room n c t δ) (hc : 0 < c) (ht : 0 < t) :
    Signal n 2 (2*(c*t)) k ((δ/2)^(2*t)) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hc ht).ne'
  rw [hl,Nat.mul_succ,add_comm]
  apply signal_pairs
  rw [Room,hl,pow_succ] at h
  have he := le_of_mul_le_mul_right h (by positivity : 0 < (2:ℝ)^n)
  have hh : 1 ≤ ((2:ℝ)^n)^l := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [he,hh]

theorem Room.strict (ht : 0 < t) (h : 2*(w^2)^t ≤ ((2:ℝ)^c)^t) :
    Room n c t (w^n) := by
  have he := pow_le_pow_left₀ (by positivity) h n
  rw [mul_pow] at he
  unfold Room
  rw [div_pow,mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hp : (2:ℝ) ≤ 2^(2*t) := le_self_pow₀ (by norm_num) (by omega)
  have he' : (2:ℝ)^n*(w^n)^(2*t) ≤ ((2:ℝ)^n)^(c*t) := by
    simp only [← pow_mul,mul_comm n (2*t),mul_comm n (c*t)] at he ⊢
    exact he
  calc
    _ = 2*(2^n*(w^n)^(2*t)) := by ring
    _ ≤ 2*((2:ℝ)^n)^(c*t) := by gcongr
    _ ≤ _ := by rw [mul_comm]; gcongr

theorem Room.exists (h : w^2 < (2:ℝ)^c) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, Room n c t (w^n) := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2 by norm_num)
    ((div_lt_one (by positivity)).mpr h)
  have hp : 0 < t := by
    by_contra! hc
    simp [show t = 0 by omega] at ht
    norm_num at ht
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at ht
  exact ⟨t,hp,fun _ => Room.strict hp (by linarith only [ht])⟩

theorem Room.critical (ht : n+1 ≤ 2*t) (h : w^2 ≤ (2:ℝ)^c) :
    Room n c t (w^n) := by
  have he := pow_le_pow_left₀ (by positivity) h (n*t)
  have he' : (w^n)^(2*t) ≤ ((2:ℝ)^n)^(c*t) := by
    simp only [← pow_mul,mul_left_comm n 2 t,mul_left_comm n c t] at he ⊢
    exact he
  unfold Room
  rw [div_pow,mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hp : (2:ℝ)^(n+1) ≤ 2^(2*t) := pow_le_pow_right₀ (by norm_num) ht
  calc
    _ = (w^n)^(2*t) * 2^(n+1) := by ring
    _ ≤ _ := mul_le_mul he' hp (by positivity) (by positivity)

end Coherent.Cycles

end QGCT.Masking
