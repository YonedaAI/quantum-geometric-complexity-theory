module

public import QGCT.Gap.RowsScale

/-!
# A quantitative eleven-eighths estimate for directed Hamiltonicity
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}

theorem estimate {m k w a c : ℝ}
    (ha : 576 ≤ a) (hk : k = 4*a) (hw : 128*a ≤ w)
    (hl : k*w ≤ m) (hu : m ≤ k*(w+2)) (hc : a*(11/8*w^2-c) ≤ 3/5*w^2) :
    (11/8-1/a)*m^2 ≤ k*(k-1)*c := by
  have ha' : 0 < a := by linarith only [ha]
  have hk' : 1 ≤ k := by linarith only [ha,hk]
  have h₁ : 0 ≤ k := by linarith only [hk']
  have h₂ : 0 ≤ w := by linarith only [hw,ha]
  have h₃ := (mul_nonneg h₁ h₂).trans hl
  have h₄ : 128*a*k ≤ m := by linarith only [mul_le_mul_of_nonneg_right hw h₁,hl]
  have h₅ : (k*w)^2 ≤ m^2 := pow_le_pow_left₀ (mul_nonneg h₁ h₂) hl _
  have h₆ : a*(11/8)*(m^2-(k*w)^2) ≤ 11/256*m^2 := by
    have hs : m^2-(k*w)^2 ≤ 4*k*m := by
      rw [sq_sub_sq,mul_comm]
      apply le_trans (mul_le_mul (show m-k*w ≤ 2*k by linarith only [hu])
        (show m+k*w ≤ 2*m by linarith only [hl]) (by positivity) (by positivity))
      exact le_of_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right h₄ h₃,mul_le_mul_of_nonneg_left hs ha'.le]
  have h₇ : a*(11/8)*k*w^2 ≤ 11/32*m^2 := by
    rw [show a*(11/8)*k*w^2 = 11/32*(k*w)^2 by rw [hk]; ring]
    linarith only [h₅]
  have h₈ : a*k*(k-1)*(11/8*w^2-c) ≤ 3/5*m^2 := by
    have h₉ : 0 ≤ k*(k-1) := mul_nonneg h₁ (sub_nonneg.mpr hk')
    linarith only [mul_le_mul_of_nonneg_left hc h₉,h₅,mul_nonneg h₁ (sq_nonneg w)]
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc,mul_sub,mul_one_div_cancel (ne_of_gt ha')]
  linarith only [h₆,h₇,h₈,sq_nonneg m]

theorem quantitative {a : ℕ} (ha : 576 ≤ a) (hm : a^3 ≤ m) :
    Credit (directedHamiltonian m) ((11/8-1/(a:ℝ))*(m:ℝ)^2) := by
  obtain ⟨q,hl,hu,hq⟩ := parameters ha hm
  have ha' : (576:ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (a:ℝ)^2 ≤ 9*q := by exact_mod_cast hq
  have hw : (128:ℝ)*a ≤ block q := by
    unfold block
    push_cast
    linarith only [large ha' hq']
  have hk : 2 ≤ 4*a := by omega
  have hp : (1:ℝ) ≤ residue m (4*a) q := by exact_mod_cast residue_pos hk hl
  apply (credit hk hl).mono
  apply le_trans _ (le_add_of_nonneg_left (sub_nonneg.mpr hp))
  apply estimate ha' _ hw (by exact_mod_cast hl) (by exact_mod_cast hu) (yield_loss ha' hq')
  push_cast
  rfl

theorem eventual (hr : r < 11/8) :
    ∃ m₀, ∀ m ≥ m₀, Credit (directedHamiltonian m) (r*(m:ℝ)^2) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (576:ℝ) (1/(11/8-r)))
  have hp : 576 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have hq : 1/(11/8-r) ≤ (a:ℝ) := (le_max_right _ _).trans ha.le
  have hs : 1/(a:ℝ) ≤ 11/8-r := by
    rwa [div_le_iff₀ (by positivity : (0:ℝ) < a),mul_comm,← div_le_iff₀ (sub_pos.mpr hr)]
  exact ⟨a^3,fun m hm => (quantitative hp hm).mono
    (mul_le_mul_of_nonneg_right (by linarith only [hs] : r ≤ 11/8-1/(a:ℝ)) (sq_nonneg _))⟩

end QGCT.Gap.Slices.Cut.Rows
