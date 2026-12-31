module

public import QGCT.Rotor.Numerator
public import QGCT.Torsion.Certificate

/-!
# Every positive rotation step is distinct and gives a free product
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion

namespace QGCT.Rotor

theorem odd_prime (n : ℕ) : ¬ 5 ∣ numerator (n+1) := by
  have he := residue n
  rw [Int.ModEq] at he
  intro h
  rw [Int.emod_eq_zero_of_dvd h] at he
  contradiction

theorem not_integral (n : ℕ) : ¬IsIntegral ℤ (6 * (cosine n : ℂ)) := by
  rw [← cast_ratio,Complex.ofReal_ratCast,show (6:ℂ)*(ratio n : ℂ) = ((6*ratio n:ℚ) : ℂ)
    by push_cast; rfl,Marked.rational]
  rintro ⟨a,ha⟩
  have hr : (a:ℝ) = 6*cosine n := by
    rw [← cast_ratio]
    exact_mod_cast ha
  have he : (a:ℝ)*5^(n+1) = 3*numerator (n+1) := by
    rw [hr,show 6*cosine n = 3*(2*cosine n) by ring,twice,mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have hh : a * 5^(n+1) = 3*numerator (n+1) := by exact_mod_cast he
  have hd : 5 ∣ 3*numerator (n+1) := hh ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) a
  have hm := (residue n).mul_left 3
  rw [Int.ModEq,Int.emod_eq_zero_of_dvd hd] at hm
  contradiction

theorem small (n : ℕ) : |cosine n| < 1 := by
  have h : |cosine n| ≤ 1 := (Complex.abs_re_le_norm (point n)).trans_eq (Circle.norm_coe _)
  apply h.lt_of_ne
  intro he
  apply not_integral n
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h
  · rw [h,Complex.ofReal_one,mul_one]
    simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 6)
  rw [h,Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one]
  simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 6).neg

theorem no_repeat {i j : ℕ} (h : i < j) : cosine i ≠ cosine j := by
  intro he
  have hq : (numerator (i+1) : ℝ) / 5^(i+1) = numerator (j+1) / 5^(j+1) := by
    rw [← twice,← twice,he]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt h
  have hf : (numerator (i+1):ℝ) * 5^(k+1) = numerator (j+1) := by
    rw [show 5^(j+1) = (5:ℝ)^(i+1)*5^(k+1) by rw [← pow_add,show i+1+(k+1)=j+1 by omega]] at hq
    field_simp at hq
    exact hq
  have hz : numerator (i+1) * 5^(k+1) = numerator (j+1) := by exact_mod_cast hf
  apply odd_prime j
  rw [← hz]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

theorem distinct : Function.Injective cosine := by
  intro i j hij
  exact le_antisymm (le_of_not_gt fun h => no_repeat h hij.symm)
    (le_of_not_gt fun h => no_repeat h hij)

theorem primitive (n : ℕ) (h : n ≠ 0) : step ^ n ≠ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  intro he
  have hc : cosine k = 1 := by rw [cosine,point,he,Circle.coe_one,Complex.one_re]
  have hh := small k
  rw [hc,abs_one] at hh
  exact lt_irrefl _ hh

theorem copies (n : ℕ) : copy U (R (small n)) := free (small n) (not_integral n)

end QGCT.Rotor
