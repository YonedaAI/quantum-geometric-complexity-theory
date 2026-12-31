module

public import QGCT.Submodular.Balance
public import Mathlib.Tactic.Ring

/-!
# Stability of conditional resampling

A row with nonnegative entries a produces pair masses a_i a_j / A, with
A the row sum plus a positive smoothing mass. A telescoping identity
bounds the change of this nonlinear map by three times the change of
the input, even at rows whose entries all vanish.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {P : Type*} (s : Finset P) (e : ℝ)

def scale (a : P → ℝ) := e + ∑ i ∈ s, a i
def cond (a : P → ℝ) (i : P) := a i / scale s e a
def joint (a : P → ℝ) (i j : P) := a i * a j / scale s e a

variable {e} (he : 0 < e)
include he

theorem scale_pos {a : P → ℝ} (ha : 0 ≤ a) : 0 < scale s e a :=
  add_pos_of_pos_of_nonneg he (sum_nonneg fun i _ => ha i)

theorem cond_nonneg {a : P → ℝ} (ha : 0 ≤ a) (i) : 0 ≤ cond s e a i :=
  div_nonneg (ha i) (scale_pos s he ha).le

theorem joint_nonneg {a : P → ℝ} (ha : 0 ≤ a) (i j) : 0 ≤ joint s e a i j :=
  div_nonneg (mul_nonneg (ha i) (ha j)) (scale_pos s he ha).le

theorem cond_total {a : P → ℝ} (ha : 0 ≤ a) : ∑ i ∈ s, cond s e a i ≤ 1 := by
  unfold cond
  rw [← sum_div, div_le_iff₀ (scale_pos s he ha), one_mul, scale]
  exact le_add_of_nonneg_left he.le

theorem joint_identity {a b : P → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j) :
    joint s e a i j - joint s e b i j =
      cond s e a i * (a j-b j) + (a i-b i) * cond s e b j +
        cond s e a i * cond s e b j * (scale s e b - scale s e a) := by
  have hx := (scale_pos s he ha).ne'
  have hy := (scale_pos s he hb).ne'
  unfold joint cond
  field_simp
  ring

theorem joint_diff {a b : P → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j) :
    |joint s e a i j - joint s e b i j| ≤
      cond s e a i * |a j-b j| + |a i-b i| * cond s e b j +
        cond s e a i * cond s e b j * |scale s e b - scale s e a| := by
  rw [joint_identity s he ha hb]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  simp only [abs_mul, abs_of_nonneg (cond_nonneg s he ha i),
    abs_of_nonneg (cond_nonneg s he hb j), le_refl]

theorem resampling_bound {a b : P → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i ∈ s, ∑ j ∈ s, |joint s e a i j - joint s e b i j| ≤
      3 * ∑ i ∈ s, |a i - b i| := by
  let d := ∑ i ∈ s, |a i - b i|
  have hd : 0 ≤ d := sum_nonneg fun _ _ => abs_nonneg _
  have hs : |scale s e b - scale s e a| ≤ d := by
    rw [abs_sub_comm, scale, scale, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have ha' := cond_total s he ha
  have hb' := cond_total s he hb
  have h₁ := mul_le_of_le_one_left hd ha'
  have h₂ := mul_le_of_le_one_right hd hb'
  have hb₀ : 0 ≤ ∑ i ∈ s, cond s e b i := sum_nonneg fun i _ => cond_nonneg s he hb i
  have h₃ := (mul_le_of_le_one_left (abs_nonneg (scale s e b - scale s e a))
    ((mul_le_of_le_one_left hb₀ ha').trans hb')).trans hs
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => joint_diff s he ha hb i j) ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  change (∑ i ∈ s, cond s e a i) * d + d * (∑ j ∈ s, cond s e b j) +
    (∑ i ∈ s, cond s e a i) * (∑ j ∈ s, cond s e b j) *
      |scale s e b - scale s e a| ≤ 3*d
  linarith only [h₁, h₂, h₃]

end QGCT.Balance
