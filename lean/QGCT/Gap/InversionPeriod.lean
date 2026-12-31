module

public import QGCT.Gap.InversionExact

/-!
# The exact period of an optimal NOT batch

For h decreases the least exact batch period is the reduced
denominator B/gcd(B,t) of the sharp normalized price m+t/B.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h N : ℕ} {S : Pool n}

def period (h : ℕ) : ℕ := slots h / Nat.gcd (slots h) (excess h)

theorem period_pos (h : ℕ) : 0 < period h :=
  Nat.div_pos (Nat.le_of_dvd (slots_pos h) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (slots_pos h))

theorem period_dvd_iff (h N : ℕ) : period h ∣ N ↔ slots h ∣ N * excess h := by
  have hp := Nat.gcd_pos_of_pos_left (excess h) (slots_pos h)
  have hg := Nat.gcd_dvd_left (slots h) (excess h)
  have ht := Nat.gcd_dvd_right (slots h) (excess h)
  have hc := Nat.coprime_div_gcd_div_gcd hp
  have hh : slots h ∣ N * excess h ↔ period h ∣ excess h / (slots h).gcd (excess h) * N := by
    rw [← Nat.mul_dvd_mul_iff_left hp (b := period h),period, Nat.mul_div_cancel' hg,
      ← Nat.mul_assoc,Nat.mul_div_cancel' ht,mul_comm N]
  rw [hh]
  exact ⟨fun hd => dvd_mul_of_dvd_right hd _,hc.dvd_of_dvd_mul_left⟩

theorem ceiling_multiple {B a : ℕ} (hb : 0 < B) :
    (a ⌈/⌉ B)*B = a ↔ B ∣ a := by
  constructor
  · intro hh
    exact ⟨_,by rw [mul_comm]; exact hh.symm⟩
  rintro ⟨k,rfl⟩
  have hh : (B*k) ⌈/⌉ B = k := by
    apply eq_of_forall_ge_iff
    intro c
    rw [ceilDiv_le_iff_le_mul hb]
    exact ⟨fun he => Nat.le_of_mul_le_mul_left he hb,Nat.mul_le_mul_left _⟩
  rw [hh,mul_comm]

theorem inversion_exact_iff (heq : decrease (panel S) = h) (N : ℕ) :
    inversionCost S N * slots h = N * (level h * slots h + excess h) ↔ period h ∣ N := by
  rw [inversion_exact heq,add_mul,mul_add,← Nat.mul_assoc,add_right_inj,
    ceiling_multiple (slots_pos h),period_dvd_iff]

theorem inversion_rate_formula (heq : decrease (panel S) = h) :
    rate (inversionRules n) ∅ S = ((level h * slots h + excess h : ℕ) : ℝ) / slots h := by
  obtain ⟨p,_,he,_,ho⟩ := inversion_attained heq
  rw [ho.rate_eq (weighted_access notCost n),score_empty,sub_zero,score_cast,he]

theorem inversion_period (heq : decrease (panel S) = h) (N : ℕ) :
    (inversionCost S N : ℝ) = N * rate (inversionRules n) ∅ S ↔ period h ∣ N := by
  rw [inversion_rate_formula heq,← mul_div_assoc,
    eq_div_iff (Nat.cast_pos.mpr (slots_pos h)).ne']
  exact_mod_cast inversion_exact_iff heq N

end QGCT.Gap.Slices
