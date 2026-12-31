module

public import QGCT.Masking.QueryCycleOdd

/-!
# Integer amplification for powered coefficients

If the magnitudes differ they are at least two units apart. A small
error in the c-th powers then bounds both magnitudes, which also
controls any high even power with exponent divisible by c minus one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity
open scoped Classical

namespace Coherent.Cycles

variable {n c m t : ℕ} {f g : BooleanFunction n} {δ : ℝ}

theorem abs_mod_two (f : BooleanFunction n) (xs : Fin m → BitString n) :
    (↑|zmoment f xs| : ZMod 2) = ↑(2^n:ℕ) := by
  have hz (b : Bool) : (zs b : ZMod 2) = 1 := by cases b <;> decide
  have hh : (zmoment f xs : ZMod 2) = ↑(2^n:ℕ) := by
    simp only [zmoment,Int.cast_sum,Int.cast_prod,hz,prod_const_one,sum_const,card_univ,
      rows,nsmul_eq_mul,mul_one]
  rcases le_total 0 (zmoment f xs) with he|he
  · rwa [abs_of_nonneg he]
  rw [abs_of_nonpos he,Int.cast_neg,hh]
  exact ZMod.neg_eq_self_mod_two _

theorem moment_gap (xs : Fin m → BitString n) (h : |moment g xs| < |moment f xs|) :
    |moment g xs|+2 ≤ |moment f xs| := by
  rw [← zmoment_cast,← zmoment_cast] at h ⊢
  have hl : |zmoment g xs| < |zmoment f xs| := by exact_mod_cast h
  have hh : (↑(|zmoment f xs| - |zmoment g xs|) : ZMod 2) = 0 := by
    rw [Int.cast_sub,abs_mod_two,abs_mod_two,sub_self]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  norm_num at ha
  exact_mod_cast (show |zmoment g xs|+2 ≤ |zmoment f xs| by omega)

theorem differing (xs : Fin m → BitString n) (h : |moment g xs| < |moment f xs|) :
    2*|moment f xs|^c ≤ |moment f xs ^ (c+1) - moment g xs ^ (c+1)| := by
  apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
  rw [abs_pow,abs_pow,pow_succ,pow_succ]
  have he := mul_le_mul_of_nonneg_left (moment_gap xs h) (pow_nonneg (abs_nonneg (moment f xs)) c)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h.le c) (abs_nonneg (moment g xs))
  linarith only [he,hh]

theorem raise_even {a b : ℝ} (h : |b| ≤ |a|) (he : |a|^c ≤ δ/2) (t : ℕ) :
    |a^(2*(c*t)) - b^(2*(c*t))| ≤ (δ/2)^(2*t) := by
  rw [← (even_two_mul _).pow_abs a,← (even_two_mul _).pow_abs b,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))]
  apply (sub_le_self _ (by positivity)).trans
  rw [← mul_assoc,mul_comm 2 c,mul_assoc,pow_mul]
  exact pow_le_pow_left₀ (by positivity) he _

theorem Close.raise (h : Close f g (c+1) m δ) (t : ℕ) :
    Close f g (2*(c*t)) m ((δ/2)^(2*t)) := by
  intro xs
  rcases lt_trichotomy |moment f xs| |moment g xs| with he|he|he
  · rw [abs_sub_comm]
    apply raise_even he.le
    linarith only [differing (c := c) xs he,h.symm xs]
  · rw [← (even_two_mul _).pow_abs (moment f xs),← (even_two_mul _).pow_abs (moment g xs),
      he,sub_self,abs_zero]
    exact (even_two_mul t).pow_nonneg _
  apply raise_even he.le
  linarith only [differing (c := c) xs he,h xs]

end Coherent.Cycles

end QGCT.Masking
