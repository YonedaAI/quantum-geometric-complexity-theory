module

public import QGCT.Contrast.Period
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform additive estimate for the half-step sum
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

theorem quadratic_sine {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) :
    x*(π-x) ≤ π*sin x := by
  have hp : π^2 ≤ 12 := by nlinarith only [pi_lt_d2,pi_pos]
  have ha : π*x ≤ 6 := by nlinarith only [mul_le_mul_of_nonneg_left hu pi_pos.le,hp]
  have h1 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ha)
  have h2 := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hx.le) pi_pos.le
  linarith only [h1,h2]

theorem half_cosecant {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) :
    x⁻¹ + (π-x)⁻¹ - 2/π ≤ (sin x)⁻¹ ∧ (sin x)⁻¹ ≤ x⁻¹ + (π-x)⁻¹ := by
  have hp : x < π := by linarith
  have hy : 0 < π-x := sub_pos.mpr hp
  have hs := sin_pos_of_pos_of_lt_pi hx hp
  constructor
  · have he : (π-x)⁻¹ ≤ 2/π := by
      rw [inv_eq_one_div,div_le_div_iff₀ hy pi_pos]
      linarith
    linarith only [he,one_div_le_one_div_of_le hs (sin_le hx.le),one_div x,one_div (sin x)]
  have h := quadratic_sine hx hu
  field_simp
  linarith

theorem cosecant {x : ℝ} (hx : 0 < x) (hu : x < π) :
    x⁻¹ + (π-x)⁻¹ - 2/π ≤ (sin x)⁻¹ ∧ (sin x)⁻¹ ≤ x⁻¹ + (π-x)⁻¹ := by
  rcases le_or_gt x (π/2) with hh|hh
  · exact half_cosecant hx hh
  have h := half_cosecant (sub_pos.mpr hu) (by linarith)
  rw [sub_sub_cancel,sin_pi_sub,add_comm (π-x)⁻¹] at h
  exact h

theorem node_pos (a : Fin n) : 0 < node a := by
  apply mul_pos _ (gap_pos n)
  positivity

def half (k : ℕ) : ℝ := (k:ℝ)+1/2
def term (a : Fin n) := (half a.val)⁻¹

theorem reciprocal (a : Fin n) : π * (n:ℝ)⁻¹ * (node a)⁻¹ = term a := by
  have hn := (size_pos n).ne'
  have hp := pi_pos.ne'
  unfold node angle gap term half
  field_simp

theorem weight_sandwich (a : Fin n) :
    term a + term (Fin.rev a) - 2*(n:ℝ)⁻¹ ≤ π * weight a ∧
      π * weight a ≤ term a + term (Fin.rev a) := by
  have hh := node_pos (Fin.rev a)
  rw [flipped] at hh
  obtain ⟨h1,h2⟩ := cosecant (node_pos a) (sub_pos.mp hh)
  have hp := (mul_pos pi_pos (inv_pos.mpr (size_pos n))).le
  rw [←reciprocal,←reciprocal,flipped,weight,div_eq_mul_inv,←mul_assoc]
  constructor
  · convert mul_le_mul_of_nonneg_left h1 hp using 1
    rw [mul_sub,mul_add,show π * (n:ℝ)⁻¹ * (2/π) = 2*(n:ℝ)⁻¹ by field_simp]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left h2 hp
end QGCT.Contrast
