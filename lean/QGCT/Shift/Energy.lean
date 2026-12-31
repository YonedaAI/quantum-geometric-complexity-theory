module

public import QGCT.Shift.Walk

/-!
# An anchored estimate on the binary shift graph

The constant in the energy inequality is uniform in the number of
bits. The dimension factor 2^m is sharp up to a factor of seven if
only one vertex is marked.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

variable {m : ℕ}

def mass (v : Cell m → ℂ) := ∑ x, ‖v x‖^2

def strain (v : Cell m → ℂ) (e : Edge m) := ‖v (step e).1 - v e.1‖^2

def energy (v : Cell m → ℂ) := ∑ e, strain v e

def rest (v : Cell m → ℂ) (a : Cell m) (j : ℕ) :=
  ∑ y, ‖v y - v (track a y j)‖^2

theorem mass_nonneg (v : Cell m → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (v : Cell m → ℂ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem three (x y z : ℂ) :
    ‖x-z‖^2 ≤ 3/2 * ‖x-y‖^2 + 3 * ‖y-z‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2
  nlinarith only [h,sq_nonneg (‖x-y‖ - 2*‖y-z‖)]

theorem recurse (v : Cell m → ℂ) (a : Cell m) {j : ℕ} (hj : j < m) :
    rest v a j ≤ 3/2 * rest v a (j+1) + 3 * (2^(m-(j+1)) * energy v) := by
  have h (y : Cell m) :
      ‖v y - v (track a y j)‖^2 ≤ 3/2 * ‖v y - v (track a y (j+1))‖^2 +
        3 * strain v (arc a y hj) := by
    rw [strain,next]
    exact three _ _ _
  have ht := sum_le_sum (s := univ) (fun y _ => h y)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (congestion (strain v) (fun _ => sq_nonneg _) a hj) (by norm_num)))

theorem remaining (v : Cell m → ℂ) (a : Cell m) (j : ℕ) (hj : j ≤ m) :
    rest v a j ≤ 6 * 2^(m-j) * energy v := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have h : rest v a m = 0 := by simp [rest]
    rw [h]
    exact mul_nonneg (by positivity) (energy_nonneg v)
  | @of_succ j hj ih =>
    apply (recurse v a hj).trans
    rw [show m-j = m-(j+1)+1 by omega,pow_succ]
    linarith only [ih]

theorem anchored (v : Cell m → ℂ) (a : Cell m) :
    ∑ y, ‖v y - v a‖^2 ≤ 6 * 2^m * energy v := by
  simpa [rest] using remaining v a 0 (Nat.zero_le _)

theorem seven (x y : ℂ) : ‖x‖^2 ≤ 7/6 * ‖x-y‖^2 + 7 * ‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2
  nlinarith only [h,sq_nonneg (‖x-y‖ - 6*‖y‖)]

theorem point (v : Cell m → ℂ) (a : Cell m) :
    mass v ≤ 7 * 2^m * (energy v + ‖v a‖^2) := by
  have h := sum_le_sum (s := univ) (fun x _ => seven (v x) (v a))
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,size,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at h
  unfold mass
  linarith only [h,anchored v a]

theorem edge_bound (v : Cell m → ℂ) (e : Edge m) :
    strain v e ≤ 2 * ‖v (step e).1‖^2 + 2 * ‖v e.1‖^2 := by
  unfold strain
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v (step e).1) (v e.1)) 2
  nlinarith only [h,sq_nonneg (‖v (step e).1‖ - ‖v e.1‖)]

theorem energy_le (v : Cell m → ℂ) : energy v ≤ 8 * mass v := by
  let f := fun e : Edge m => ‖v e.1‖^2
  have hf : ∑ e, f e = 2 * mass v := by
    rw [Fintype.sum_prod_type]
    simp [f,mass,mul_sum,two_mul]
  have hs : ∑ e, f (step e) = 2 * mass v := ((edgeEquiv m).sum_comp f).trans hf
  have ht := sum_le_sum (s := univ) (fun e _ => edge_bound v e)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  exact ht.trans (by
    change 2 * (∑ e, f (step e)) + 2 * (∑ e, f e) ≤ _
    rw [hf,hs]; linarith)

end QGCT.Shift
