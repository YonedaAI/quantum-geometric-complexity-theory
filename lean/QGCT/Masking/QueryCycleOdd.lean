module

public import QGCT.Masking.QueryCycleRobust

/-!
# The critical signal for odd powers

A translate of the target occurs on all three diagonals of the first
three slots. Each pair meets at the same constant tuple, so the
multiplicity is at least three times the space size minus two.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n m k l : ℕ} {δ : ℝ}

theorem energy_three_full (f : BooleanFunction n) (a : Fin 1 → BitString n)
    (z : Fin m → BitString n) :
    (3*(2:ℝ)^n-2) * (m:ℝ)^(2*k) ≤ energy 3 k (row f 1 a) z f := by
  let M := (m:ℝ)^(2*k)
  let F := fun b => (correlation (row f 1 a) z (row f 3 b) (origin n))^(2*k)
  let T := fun (x y : BitString n) => ∑ b : Fin 1 → BitString n, F (Fin.cons x (Fin.cons y b))
  have hh (x y : BitString n) (b : Fin 1 → BitString n)
      (he : row f 3 (Fin.cons x (Fin.cons y b)) = row f 1 a) :
      M ≤ T x y := by
    apply le_trans _ (single_le_sum (f := fun b : Fin 1 → BitString n =>
      F (Fin.cons x (Fin.cons y b))) (fun _ _ => (even_two_mul k).pow_nonneg _) (mem_univ b))
    simp only [F,he,M]
    unfold origin
    rw [at_origin]
  have hx (x : BitString n) : 2*M + (if x = a 0 then (2^n-2)*M else 0) ≤ ∑ y, T x y := by
    have h₁ := hh x x a (equal_pair f x a)
    have ht (y : BitString n) : 0 ≤ T x y := sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _
    split_ifs with he
    · subst x
      have hu (y : BitString n) : M ≤ T (a 0) y :=
        hh _ _ (fun _ => y) (by
          funext u
          simp only [row,Noise.combine,Fin.cons_zero,Fin.cons_succ]
          cases translates f y u <;> cases translates f (a 0) u <;> rfl)
      apply le_trans _ (sum_le_sum (s := univ) fun y _ => hu y)
      rw [sum_const,card_univ,rows,nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
    have h₂ := hh x (a 0) (fun _ => x) (by
      funext u
      simp only [row,Noise.combine,Fin.cons_zero,Fin.cons_succ]
      cases translates f x u <;> cases translates f (a 0) u <;> rfl)
    rw [add_zero,two_mul]
    apply (add_le_add h₁ h₂).trans
    rw [← sum_pair he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => ht y
  change _ ≤ ∑ b, F b
  rw [pair_sum (c := 1)]
  apply le_trans _ (sum_le_sum (s := univ) fun x _ => hx x)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,rows,nsmul_eq_mul]
  unfold M
  push_cast
  exact le_of_eq (by ring)

theorem energy_three (f : BooleanFunction n) (a : Fin 1 → BitString n)
    (z : Fin m → BitString n) :
    (2*(2:ℝ)^n-1) * (m:ℝ)^(2*k) ≤ energy 3 k (row f 1 a) z f := by
  apply le_trans _ (energy_three_full ..)
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]) (by positivity)

theorem signal_two (hn : 2 ≤ n) (h : δ ≤ 2*((2:ℝ)^n)^(l+1)) :
    Signal n 1 (3+2*l) k δ := by
  intro f a m z
  apply le_trans _ (energy_many (c := 3) l (row f 1 a) z f)
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy_three_full (k := k) f a z) (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hN : (4:ℝ) ≤ 2^n := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have hL : 1 ≤ ((2:ℝ)^n)^l := one_le_pow₀ (by linarith)
  rw [pow_succ] at h
  nlinarith only [hN,h,hL]

theorem signal_odd (hn : 0 < n) (h : δ ≤ ((2:ℝ)^n)^(l+1)) :
    Signal n 1 (3+2*l) k δ := by
  intro f a m z
  apply le_trans _ (energy_many (c := 3) l (row f 1 a) z f)
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy_three (k := k) f a z) (by positivity))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hN : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) hn.ne'
  have hL : 1 ≤ ((2:ℝ)^n)^l := one_le_pow₀ (by linarith)
  rw [pow_succ] at h
  nlinarith only [hN,h,hL]

end Coherent.Cycles

end QGCT.Masking
