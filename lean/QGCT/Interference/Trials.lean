module

public import QGCT.Interference.Binary

/-!
# A finite error bound for repeated, independent measurements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

def amplify (p : ℝ) (r : ℕ) := 1 - (1-p)^r

@[simp] theorem amplify_zero (r : ℕ) : amplify 0 r = 0 := by simp [amplify]

theorem amplify_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (r : ℕ) :
    amplify p r ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr hp.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h (sub_le_self _ hp.1)),
         sub_le_self _ (pow_nonneg h r)⟩

theorem miss_bound {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {r k : ℕ}
    (hk : (k : ℝ) ≤ r*p) : 1 - amplify p r ≤ 1 / ((k:ℝ)+1) := by
  rw [amplify,sub_sub_cancel,le_div_iff₀ (by positivity)]
  have hp0 := hp.1
  have h := sub_nonneg.mpr hp.2
  calc
    (1-p)^r * ((k:ℝ)+1) ≤ (1-p)^r * (1+p)^r := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h _)
      exact le_trans (by linarith) (one_add_mul_le_pow (a:=p) (by linarith) r)
    _ ≤ 1 := by
      rw [←mul_pow]
      exact pow_le_one₀ (mul_nonneg h (by positivity)) (by nlinarith [sq_nonneg p])

def trials (h k : ℕ) := k * 4^h

theorem trials_bound {p : ℝ} {h : ℕ} (hp : ((2:ℝ)⁻¹)^(2*h) ≤ p) (k : ℕ) :
    (k:ℝ) ≤ (trials h k:ℝ)*p := by
  have he : ((2:ℝ)⁻¹)^(2*h) = ((4:ℝ)^h)⁻¹ := by
    rw [pow_mul, inv_pow, inv_pow]
    norm_num
  rw [he, ←one_div, div_le_iff₀ (by positivity)] at hp
  unfold trials
  push_cast
  rw [mul_assoc, mul_comm ((4:ℝ)^h)]
  exact le_mul_of_one_le_right (by positivity) hp

open Routing

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ} (B : Checks I n J)

def hit (k : ℕ) := amplify (post Set.univ (channels B) start finish) (trials (channels B).length k)

theorem hit_mem (k : ℕ) : hit B k ∈ Set.Icc (0:ℝ) 1 :=
  amplify_mem (post_mem _ _ _ _) _

theorem hit_invalid (k : ℕ) (h : ¬Valid B) : hit B k = 0 := by
  exact (congrArg (fun p => amplify p _) ((post_zero _ _ _ _).mpr
    (mt (validity B).mp h))).trans (amplify_zero _)

theorem hit_valid (k : ℕ) (h : Valid B) : 1 - hit B k ≤ 1 / ((k:ℝ)+1) :=
  miss_bound (post_mem _ _ _ _) (trials_bound (channel_bound B h) k)
end QGCT.Interference
