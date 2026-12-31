module

public import QGCT.Contrast.Fourier

/-!
# Real Fourier resolution and the possible exceptional character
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

theorem phase_zero (j l : Fin n) (hne : j ≠ l) : sin (phase j l) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show phase j l = -phase l j by unfold phase;ring,sin_neg]
    exact neg_ne_zero.mpr (sep h).ne'
  exact (sep h).ne'

theorem resolve (j l : Fin n) : (∑ k : Fin n, cos (freq k.val (phase j l))) =
    if j = l then (n:ℝ) else 0 := by
  by_cases h : j = l
  · simp [h,freq,phase]
  rw [ite_eq_right h]
  have hh : 2*(n:ℝ)*phase j l = (j.val:ℝ)*(2*π) - (l.val:ℝ)*(2*π) := by
    unfold phase
    linear_combination 2*((j.val:ℝ)-l.val)*period n
  have h1 := cosine_sum n (phase j l)
  have h2 := sine_sum n (phase j l)
  rw [hh,sin_sub_nat_mul_two_pi] at h1
  rw [hh,cos_sub_nat_mul_two_pi] at h2
  have h0 : sin ((j.val:ℝ)*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 j.val
  rw [h0] at h1
  have h3 : cos ((j.val:ℝ)*(2*π)) = 1 := by simp
  rw [h3,sub_self] at h2
  have hn : 2 * sin (phase j l) ≠ 0 := mul_ne_zero two_ne_zero (phase_zero j l h)
  have hc := (mul_eq_zero.mp h1).resolve_right hn
  have hs := (mul_eq_zero.mp h2).resolve_right hn
  have he (k : Fin n) : freq k.val (phase j l) = mode k.val (phase j l) - phase j l := by
    unfold freq mode
    ring
  simp only [he,cos_sub,sum_add_distrib,←sum_mul,hc,hs,zero_mul,zero_add]

def alt (j : Fin n) := cos ((j.val:ℝ)*π)
def checker (n : ℕ) : Board n := Matrix.vecMulVec alt alt

theorem middle_cos {k : Fin n} (hk : 2*k.val = n) (j l : Fin n) :
    cos (freq k.val (phase j l)) = checker n j l := by
  have hh : 2*(k.val:ℝ) = n := by exact_mod_cast hk
  rw [freq,hh,show (n:ℝ) * phase j l = j.val*π-l.val*π by
    unfold phase
    linear_combination ((j.val:ℝ)-l.val) * period n,cos_sub,sin_nat_mul_pi,zero_mul,add_zero]
  rfl

theorem middle_sin {k : Fin n} (hk : 2*k.val = n) (j l : Fin n) :
    sin (freq k.val (θ j l)) = checker n j l := by
  have hh : 2*(k.val:ℝ) = n := by exact_mod_cast hk
  have he : freq k.val (θ j l) = freq k.val (phase j l) + π/2 := by
    unfold θ angle freq phase
    rw [hh]
    linear_combination (1/2:ℝ)*period n
  rw [he,sin_add_pi_div_two,middle_cos hk]
end QGCT.Contrast
