module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Summable inverse square gaps for the quadratic spectrum

All estimates apply to arbitrary finite sections, with no density
assumption. The integer n indexes the positive energy (n+1)^2.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset

namespace QGCT.Response

def energy (n : ℕ) := (n+1)^2

theorem increasing : StrictMono energy := by
  intro m n h
  exact Nat.pow_lt_pow_left (Nat.succ_lt_succ h) (by decide)

theorem energy_ge (n : ℕ) : n+1 ≤ energy n :=
  Nat.le_self_pow (by decide : 2 ≠ 0) _

def majorant (n : ℕ) : ℝ := 2 / ((n+1:ℝ)*(n+2:ℝ))

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n := by unfold majorant; positivity

theorem majorant_bound (n : ℕ) : 1/((n:ℝ)+1)^2 ≤ majorant n := by
  unfold majorant
  field_simp
  linarith

theorem majorant_range (n : ℕ) :
    ∑ i ∈ range n, majorant i = 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,majorant,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    ring

theorem majorant_sum (s : Finset ℕ) : ∑ i ∈ s, majorant i ≤ 2 := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  apply le_trans (sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => majorant_nonneg i))
  rw [majorant_range]
  exact sub_le_self _ (by positivity)

theorem gap_bound {i j : ℕ} (h : i < j) :
    (2 / |(energy i:ℝ) - energy j|)^2 ≤ majorant i * majorant (j-(i+1)) := by
  have ht : (energy i:ℝ) < energy j := by exact_mod_cast increasing h
  have hp : (0:ℝ) < j-i := sub_pos.mpr (by exact_mod_cast h)
  have he : 2*((i:ℝ)+1)*(j-i:ℝ) ≤ |(energy i:ℝ)-energy j| := by
    rw [abs_of_neg (sub_neg.mpr ht),energy,energy]
    push_cast
    nlinarith only [sq_nonneg ((j:ℝ)-i)]
  refine le_trans ?_ (mul_le_mul (majorant_bound i) (majorant_bound (j-(i+1)))
    (by positivity) (majorant_nonneg i))
  rw [Nat.cast_sub h,Nat.cast_succ,show (j:ℝ)-(i+1)+1 = j-i by ring]
  calc
    _ ≤ (2 / (2*((i:ℝ)+1)*(j-i)))^2 := by gcongr
    _ = _ := by field_simp

def upper (i j : ℕ) := if i < j then majorant i * majorant (j-(i+1)) else 0

theorem upper_sum (s : Finset ℕ) (i : ℕ) : ∑ j ∈ s, upper i j ≤ majorant i * 2 := by
  let f (j : ℕ) := j - (i+1)
  let t := s.filter (i < ·)
  have hi : Set.InjOn f (t : Set ℕ) := by
    intro x hx y hy h
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    unfold f at h
    omega
  have hs := majorant_sum (t.image f)
  rw [sum_image hi] at hs
  unfold upper
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (majorant_nonneg i)

theorem two_sided {i j : ℕ} (h : i ≠ j) :
    (2 / |(energy i:ℝ) - energy j|)^2 ≤ upper i j + upper j i := by
  rcases lt_or_gt_of_ne h with he|he
  · simpa [upper,he,not_lt.mpr he.le] using gap_bound he
  rw [abs_sub_comm]
  simpa [upper,he,not_lt.mpr he.le] using gap_bound he

theorem total (s : Finset ℕ) : ∑ i ∈ s, ∑ j ∈ s, (upper i j + upper j i) ≤ 8 := by
  have h : ∑ i ∈ s, ∑ j ∈ s, upper i j ≤ 4 := by
    refine le_trans (sum_le_sum (fun i _ => upper_sum s i)) ?_
    rw [← sum_mul]
    linarith only [majorant_sum s]
  have h' : ∑ i ∈ s, ∑ j ∈ s, upper j i ≤ 4 := by rw [sum_comm]; exact h
  simp only [sum_add_distrib]
  linarith only [h,h']

end QGCT.Response
