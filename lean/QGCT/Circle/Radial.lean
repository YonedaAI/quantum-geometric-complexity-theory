module

public import QGCT.Circle.Determinant
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Auxiliary points on a radius

Use k ≤ n points separated by (2n)⁻². Their distances from a unit
point decrease by a factor whose nth power is at least one half.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {n k : ℕ} {u z : ℂ}

def step (n : ℕ) := ((2 * (n : ℝ)) ^ 2)⁻¹

def shrink (n i : ℕ) := 1 - i * step n

def pad (n : ℕ) (u : ℂ) (i : Fin k) := (shrink n i.val : ℂ) * u

theorem radius {i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    0 ≤ shrink n i ∧ shrink n i ≤ 1 ∧ 1/2 ≤ shrink n i ^ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have ha : 0 ≤ i * step n := by unfold step; positivity
  have hb : (n : ℝ) * (i * step n) ≤ 1/2 := by
    unfold step
    rw [← mul_assoc,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hc : (i : ℝ) * step n ≤ 1/2 :=
    (le_mul_of_one_le_left ha hn').trans hb
  unfold shrink
  refine ⟨by linarith,by linarith,?_⟩
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (a := -((i : ℝ) * step n)) (by linarith) n)
  linarith

theorem contract (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * ‖u - z‖ ≤ ‖(a : ℂ) * u - z‖ := by
  have he : ‖(a : ℂ) * u - z‖^2 = a * ‖u-z‖^2 + (1-a)^2 := by
    have e : ‖(a : ℂ) * u - z‖^2 = a * ‖u-z‖^2 + (a^2-a)*‖u‖^2 + (1-a)*‖z‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [e,hu,hz]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,he]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : a^2 ≤ a) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem pad_norm (hn : 0 < n) (hk : k ≤ n) (hu : ‖u‖ = 1) (i : Fin k) :
    ‖pad n u i‖ ≤ 1 := by
  obtain ⟨ha,hb,_⟩ := radius hn (i.isLt.le.trans hk)
  rwa [pad,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem pad_gap (hn : 0 < n) (hu : ‖u‖ = 1) {i j : Fin k} (h : i < j) :
    step n ≤ ‖pad n u i - pad n u j‖ := by
  rw [pad,pad,← sub_mul,norm_mul,hu,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  have ht : 0 < step n := by unfold step; positivity
  unfold shrink
  nlinarith

theorem pad_delta (hn : 0 < n) (hu : ‖u‖ = 1) :
    step n ^ (k*k) ≤ delta (pad (k := k) n u) := by
  have ht : 0 ≤ step n := by unfold step; positivity
  have he : (∏ _ : Fin k, ∏ _ : Fin k, step n) = step n ^ (k*k) := by simp [pow_mul]
  rw [← he]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => ht)) fun i _ =>
    prod_le_prod₀ (fun _ _ => ht) fun j _ => ?_
  split
  · have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold step
    exact inv_le_one_of_one_le₀ (by nlinarith)
  · rcases lt_or_gt_of_ne (by assumption : j ≠ i) with h|h
    · exact pad_gap hn hu h
    · rw [norm_sub_rev]
      exact pad_gap hn hu h

end QGCT.Circle
