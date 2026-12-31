module

public import QGCT.Cuts.Update

/-!
# The mean is a mode of a binomial law with integral expectation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

def weight (p : ℝ) (k j : ℕ) := p^j * (1-p)^(k-j)
def binom (p : ℝ) (k j : ℕ) := (k.choose j:ℝ) * weight p k j

variable {k i j : ℕ} {p : ℝ}

theorem weight_pos (hp : 0 ≤ p) (hu : p ≤ 1) (k j : ℕ) : 0 ≤ weight p k j :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _)

theorem binom_pos (hp : 0 ≤ p) (hu : p ≤ 1) (k j : ℕ) : 0 ≤ binom p k j :=
  mul_nonneg (Nat.cast_nonneg _) (weight_pos hp hu _ _)

theorem binom_balance (hj : j < k) (p : ℝ) :
    ((j:ℝ)+1)*(1-p)*binom p k (j+1) = ((k:ℝ)-j)*p*binom p k j := by
  have h : (k.choose (j+1):ℝ)*(j+1) = k.choose j * ((k:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq k j
  unfold binom weight
  rw [show k-j = k-(j+1)+1 by omega,pow_succ p,pow_succ (1-p)]
  linear_combination (p * p^j * (1-p) * (1-p)^(k-(j+1))) * h

theorem binom_step (hp : 0 ≤ p) (hu : p < 1) (he : k*p = (i:ℝ)) (hj : j < k) :
    (j < i → binom p k j ≤ binom p k (j+1)) ∧
    (i ≤ j → binom p k (j+1) ≤ binom p k j) := by
  have hh := binom_balance hj p
  have ht := binom_pos hp hu.le k j
  have hl : 0 < ((j:ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hu)
  constructor
  · intro h
    have hx : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    have hc : ((j:ℝ)+1)*(1-p) ≤ (k-j:ℝ)*p := by linarith
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hc ht).trans_eq hh.symm) hl
  intro h
  have hx : (i:ℝ) ≤ j := by exact_mod_cast h
  have hc : ((k:ℝ)-j)*p ≤ (j+1:ℝ)*(1-p) := by linarith
  exact le_of_mul_le_mul_left (hh.le.trans (mul_le_mul_of_nonneg_right hc ht)) hl

theorem mode (hp : 0 ≤ p) (hu : p < 1) (he : k*p = (i:ℝ)) (hi : i < k)
    (j : ℕ) : binom p k j ≤ binom p k i := by
  by_cases hj : k < j
  · rw [binom,Nat.choose_eq_zero_of_lt hj,Nat.cast_zero,zero_mul]
    exact binom_pos hp hu.le _ _
  rcases le_total j i with h|h
  · clear hj
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact ((binom_step hp hu he (hj.trans hi)).1 hj).trans ih
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ((binom_step hp hu he (by omega : j < k)).2 h).trans (ih (by omega))

end QGCT.Cuts
