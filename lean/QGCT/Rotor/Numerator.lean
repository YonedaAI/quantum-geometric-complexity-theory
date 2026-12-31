module

public import QGCT.Torsion.Rational
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Integer numerators for a fixed rational rotation

The trace sequence for the Gaussian integer 3+4i is one modulo
five at every positive step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion

namespace QGCT.Rotor

def numerator : ℕ → ℤ
  | 0 => 2
  | 1 => 6
  | n+2 => 6*numerator (n+1) - 25*numerator n

theorem residue (n : ℕ) : numerator (n+1) ≡ 1 [ZMOD 5] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [numerator]
    have h₁ : 6 ≡ 1 [ZMOD 5] := by decide
    have h₂ : 25 ≡ 0 [ZMOD 5] := by decide
    simpa only [one_mul,zero_mul,sub_zero] using
      (h₁.mul ih).sub (h₂.mul (Int.ModEq.refl (numerator n)))

def gaussian : ℂ := 3 + 4 * Complex.I

theorem gauss_square : gaussian ^ 2 = 6*gaussian - 25 := by
  unfold gaussian
  linear_combination 16 * Complex.I_sq

theorem power_trace (n : ℕ) :
    gaussian ^ n + conj (gaussian ^ n) = (numerator n : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [numerator]
  | one => norm_num [numerator,gaussian,map_ofNat]; ring
  | more n h₀ h₁ =>
    have h : gaussian ^ (n+2) = 6*gaussian ^ (n+1) - 25*gaussian ^ n := by
      rw [pow_add,gauss_square,pow_succ]
      ring
    rw [h,numerator]
    push_cast
    simp only [map_sub,map_mul,map_ofNat]
    linear_combination 6*h₁ - 25*h₀

def step : Circle := ⟨gaussian/5,by
  apply mem_sphere_zero_iff_norm.mpr
  have hg : ‖gaussian‖ = 5 := by
    have h₂ : ‖gaussian‖^2 = 25 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      norm_num [gaussian]
    nlinarith [norm_nonneg gaussian]
  rw [norm_div,hg]
  norm_num⟩

def point (n : ℕ) : Circle := step ^ (n+1)

def cosine (n : ℕ) := (point n : ℂ).re

theorem twice (n : ℕ) :
    2*cosine n = (numerator (n+1) : ℝ) / 5^(n+1) := by
  apply Complex.ofReal_injective
  rw [cosine,← Complex.add_conj,point,Circle.coe_pow]
  change (gaussian/5)^(n+1) + conj ((gaussian/5)^(n+1)) = _
  rw [div_pow,map_div₀,map_pow _ (5:ℂ),map_ofNat,← add_div,power_trace]
  push_cast
  rfl

def ratio (n : ℕ) : ℚ := numerator (n+1) / (2*5^(n+1))

theorem cast_ratio (n : ℕ) : (ratio n : ℝ) = cosine n := by
  rw [ratio]
  push_cast
  have h := twice n
  field_simp at h ⊢
  linarith

end QGCT.Rotor
