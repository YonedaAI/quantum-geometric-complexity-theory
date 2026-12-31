module

public import QGCT.Masking.QueryVectorPanelPrice

/-!
# Explicit integer conditions for the rounding window
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {r c h : ℕ}

def tuned (j h : ℕ) := (2^h-1)*2^(j-(3*h+2))

theorem deficit_le (hgap : w+j+h ≤ n) (d : ℕ) :
    deficit n j w (2^h-1) d ≤ ((d:ℝ)+2)/2^h := by
  have hh : (2:ℝ)^(w+j) * 2^h ≤ 2^n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hgap
  have hx : (2:ℝ)^(w+j)/2^n ≤ 1/2^h := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hh
  have he : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have ht' : ((2^h-1:ℕ):ℝ)+1 = 2^h := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ 2^h from Nat.one_le_pow _ _ (by decide))
  rw [deficit,ht']
  have ht := mul_le_mul he hx (by positivity) (by positivity)
  rw [← mul_div_assoc (d:ℝ),mul_one] at ht
  rw [add_div]
  linarith only [ht]

/-- The first bound works at arbitrary index. The second keeps the larger
slack available when the entire context factor is dyadic. -/
def Budget (h d r c : ℕ) :=
  0<c ∧ d+2 ≤ 2^h ∧
    (2*d^r*c*r*(d+2)<2^h ∨ ((∃ a : ℕ, d^r*c = 2^a) ∧ 2*r*(d+2)<2^h))

theorem Budget.fits (hgap : w+j+h ≤ n) (hd : 0<d) (hb : Budget h d r c) :
    Fits d r c (deficit n j w (2^h-1) d) := by
  have he := deficit_le hgap d
  have hu : deficit n j w (2^h-1) d ≤ 1 := by
    apply he.trans
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hb.2.1
  rcases hb.2.2 with hh | ⟨⟨a,ha⟩,hh⟩
  · refine fits_of_small hd hb.1 hu ?_
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)*d^r*c*r)).trans_lt
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  apply fits_of_dyadic ha hu
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)*r)).trans_lt
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast hh

theorem tuned_lower (hh : 0<h) (hj : l+3*h+4 ≤ j) : 4 * 2^l ≤ tuned j h := by
  have ht : 0 < 2^h-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hh.ne')
  apply le_trans _ (Nat.le_mul_of_pos_left _ ht)
  rw [show 4=(2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
