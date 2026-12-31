module

public import QGCT.Masking.QueryVectorNecessary

/-!
# Testing arbitrary sparse output tables against a constant reference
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

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

def blank (n j : ℕ) : BitString n → BitString j := fun _ => origin j

variable (R : Reader (BitString m) n j c) (F : BitString n → BitString j)

def Reader.defaultOracle : BooleanFunction m := fun i => R.read i (fun _ => origin j)

theorem Reader.blank_row (a : Fin c → BitString n) :
    R.row (blank n j) a = R.defaultOracle := rfl

theorem constant_incidence (i : BitString m) :
    (#{a | R.row F a i ≠ R.defaultOracle i}:ℝ)*2^n ≤
      c*(edits F (blank n j):ℝ)*(2^n)^c := by
  rw [← sum_boole]
  refine le_trans (b:=(∑ a : Fin c → BitString n,
    collisions F (blank n j) {R.site i} a)*2^n) ?_ ?_
  swap
  · rw [collision_sum,card_singleton,Nat.cast_one,mul_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  split_ifs with ha
  · exact (R.coupling F (blank n j) {R.site i} a).resolve_left
      fun he => ha (he i (mem_singleton_self _))
  exact collision_nonneg ..

theorem constant_effect (E : Experiment m t) :
    |R.observed F E.accept - R.observed (blank n j) E.accept| / (2^n)^c ≤
      4*c*t^2*edits F (blank n j)/2^n := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ
    (fun i => #{a | R.row F a i ≠ R.defaultOracle i}) univ_nonempty
  have hh := E.indexed (f:=R.row F) (g:=R.defaultOracle) (fun a => hi a (mem_univ _))
  rw [sum_sub_distrib,abs_sub_comm] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(2:ℝ)^n)).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (constant_incidence R F i) (by positivity)).trans_eq
  ring

variable (P : Policy m d)

theorem constant_tv (hk : ∀ y, #(univ.image (P.addr y)) ≤ k) :
    tv R P F (blank n j) ≤ c*(k:ℝ)*edits F (blank n j)/2^n := by
  obtain ⟨y,hy,_⟩ := P.path R.defaultOracle
  let S := (univ.image (P.addr y)).image R.site
  have hh (a : Fin c → BitString n) :
      ∑ z, |path P z (R.row F a) - path P z (R.row (blank n j) a)| ≤
        2*collisions F (blank n j) S a := by
    rcases R.coupling F (blank n j) S a with ha|ha
    · have hy' : P.consistent (R.row F a) y := fun i =>
        (ha _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)))).trans (hy i)
      have he (z) : P.consistent (R.row F a) z ↔ P.consistent (R.row (blank n j) a) z := by
        constructor
        · intro hz
          rw [(P.path (R.row F a)).unique hz hy']
          exact hy
        intro hz
        rw [(P.path R.defaultOracle).unique hz hy]
        exact hy'
      simp only [path,he,sub_self,abs_zero,sum_const_zero]
      exact mul_nonneg (by norm_num) (collision_nonneg ..)
    exact (path_pair P _ _).trans (by simpa using ha)
  rw [tv,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold Reader.observed
  simp only [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => hh a)
    (by positivity : 0≤(2:ℝ)^n)).trans
  rw [← mul_sum,mul_assoc,collision_sum,mul_left_comm 2]
  have hs : (#S:ℝ) ≤ k := Nat.cast_le.mpr (card_image_le.trans (hk y))
  gcongr

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
