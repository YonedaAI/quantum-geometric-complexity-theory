module

public import QGCT.Gap.TourScale

/-!
# Asymptotic coverage bound with a finite threshold

For a ≥ 625 and m ≥ a³ the normalized value is at least
(4/3 − 1/a)m². In particular any constant below four thirds
works for all sufficiently large m.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {q d : ℕ} {J : Finset (Fin k)} {r : ℝ}

theorem estimate {m k w a c : ℝ}
    (ha : 625 ≤ a) (hk : k = 4*a) (hw : 150*a ≤ w)
    (hl : k*w ≤ m) (hu : m ≤ k*(w+6)) (hc : a*(4/3*w^2-c) ≤ 5/9*w^2) :
    (4/3-1/a)*m^2 ≤ k*(k-1)*c - 1 := by
  have ha' : 0 < a := by linarith only [ha]
  have hk' : 1 ≤ k := by linarith only [ha,hk]
  have h₁ : 0 ≤ k := by linarith only [hk']
  have h₂ : 0 ≤ w := by linarith only [hw,ha]
  have h₃ := (mul_nonneg h₁ h₂).trans hl
  have h₄ : 150*a*k ≤ m := by linarith only [mul_le_mul_of_nonneg_right hw h₁,hl]
  have h₅ : 150*a ≤ m := by linarith only [h₄,mul_le_mul_of_nonneg_left hk' ha'.le]
  have h₆ : (k*w)^2 ≤ m^2 := pow_le_pow_left₀ (mul_nonneg h₁ h₂) hl _
  have h₇ : a ≤ m^2/225 := by
    have hx : 225 ≤ m := by linarith only [h₅,ha]
    nlinarith only [h₅,ha,mul_le_mul_of_nonneg_right hx h₃]
  have h₈ : a*(4/3)*(m^2-(k*w)^2) ≤ 8/75*m^2 := by
    have hs : m^2-(k*w)^2 ≤ 12*k*m := by
      rw [sq_sub_sq,mul_comm]
      apply le_trans (mul_le_mul (show m-k*w ≤ 6*k by linarith only [hu])
        (show m+k*w ≤ 2*m by linarith only [hl]) (by positivity) (by positivity))
      exact le_of_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right h₄ h₃,mul_le_mul_of_nonneg_left hs ha'.le]
  have h₉ : a*(4/3)*k*w^2 ≤ 1/3*m^2 := by
    rw [show a*(4/3)*k*w^2 = 1/3*(k*w)^2 by rw [hk]; ring]
    linarith only [h₆]
  have h₁₀ : a*k*(k-1)*(4/3*w^2-c) ≤ 5/9*m^2 := by
    have h₁₁ : 0 ≤ k*(k-1) := mul_nonneg h₁ (sub_nonneg.mpr hk')
    linarith only [mul_le_mul_of_nonneg_left hc h₁₁,h₆,mul_nonneg h₁ (sq_nonneg w)]
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc,mul_sub,mul_one_div_cancel (ne_of_gt ha')]
  linarith only [h₇,h₈,h₉,h₁₀]

theorem quantitative {a : ℕ} (ha : 625 ≤ a) (hm : a^3 ≤ m) :
    Credit (directedHamiltonian m) ((4/3-1/(a:ℝ))*(m:ℝ)^2) := by
  obtain ⟨q,hl,hu,hq⟩ := parameters ha hm
  have ha' : (625:ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (a:ℝ)^2 ≤ 25*q := by exact_mod_cast hq
  have hw : (150:ℝ)*a ≤ width q := by
    unfold width
    push_cast
    linarith only [width_large ha' hq']
  apply (credit (by omega) hl).mono
  apply estimate ha' _ hw (by exact_mod_cast hl) (by exact_mod_cast hu) (coefficient_loss ha' hq')
  push_cast
  rfl

theorem eventual (hr : r < 4/3) :
    ∃ m₀, ∀ m ≥ m₀, Credit (directedHamiltonian m) (r*(m:ℝ)^2) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (625:ℝ) (1/(4/3-r)))
  have hp : 625 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have hq : 1/(4/3-r) ≤ (a:ℝ) := (le_max_right _ _).trans ha.le
  have hs : 1/(a:ℝ) ≤ 4/3-r := by
    rwa [div_le_iff₀ (by positivity : (0:ℝ) < a),mul_comm,← div_le_iff₀ (sub_pos.mpr hr)]
  exact ⟨a^3,fun m hm => (quantitative hp hm).mono
    (mul_le_mul_of_nonneg_right (by linarith only [hs] : r ≤ 4/3-1/(a:ℝ)) (sq_nonneg _))⟩

end QGCT.Gap.Slices.Cut.Tour
