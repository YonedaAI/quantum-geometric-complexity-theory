module

public import QGCT.Intersection.Ray

/-!
# Finite size loss at the universal projection threshold
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

theorem separation_polynomial {d : ℝ} (hd : 0 ≤ d) (h : d ≤ sharp) :
    4*(sharp-d) ≤ 4*(1-d)-d^4 - (4-3*d-2*d^2)*d^2 - d^3 := by
  have h₁ : (sharp+d+2) * (2-d^2) ≥ 4 := by
    have he : (sharp+d+2)*d^2 ≤ 4*d := by
      calc
        _ ≤ 4*d^2 := mul_le_mul_of_nonneg_right (by linarith [sharp_lt]) (sq_nonneg _)
        _ ≤ _ := by nlinarith [sharp_lt]
    linarith
  calc
    _ ≤ (sharp-d)*((sharp+d+2)*(2-d^2)) := by
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h)
    _ = _ := by linear_combination (2-d^2)*sharp_eq

theorem finite_bound {r d h a b : ℝ} (hr : 1 ≤ r) (hh : 0 < h) (hd : 0 ≤ d) (hs : d ≤ sharp)
    (ha : r*a ≤ (r*d^2+1)*h)
    (hb : r*b ≤ d*(r*a) + h)
    (hc : r*((4*(1-d)-d^4)*h) ≤ r*(4-3*d-2*d^2)*a + (r+1)*b + 14*h) :
    r*(sharp-d) ≤ 6 := by
  have ht : d ≤ 3/4 := by nlinarith [sharp_eq]
  have hl : 0 ≤ 4-3*d-2*d^2 := by nlinarith
  have hr' : 0 < r := by linarith
  have hu : r*b ≤ r*d^3*h + 2*h := by
    linarith only [hb,mul_le_mul_of_nonneg_left ha hd,
      mul_le_mul_of_nonneg_right (show d ≤ 1 by linarith) hh.le]
  have hv : b ≤ 3*h := by
    apply le_of_mul_le_mul_left _ hr'
    have he : d^3 ≤ 1 := by simpa using pow_le_pow_left₀ hd (show d ≤ 1 by linarith) 3
    linarith only [hu,mul_le_mul_of_nonneg_right he (mul_pos hr' hh).le,
      mul_le_mul_of_nonneg_right hr hh.le]
  have hx := mul_le_mul_of_nonneg_right (separation_polynomial hd hs) (mul_pos hr' hh).le
  apply le_of_mul_le_mul_right _ hh
  linarith only [hx,hh,hc,hu,hv,mul_le_mul_of_nonneg_left ha hl,
    mul_le_mul_of_nonneg_right (show 4-3*d-2*d^2 ≤ 4 by nlinarith) hh.le]
end QGCT.Intersection
