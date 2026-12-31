module

public import QGCT.Masking.PairTensor

/-!
# The Fourier transform of the autocorrelation and bitwise centering

Use the indicator of the accepting set. Its autocorrelation has
transform equal to the square of the indicator transform. Translating
by the bitwise XOR of the accepting inputs selects the signs of these
square roots when the acceptance count is odd.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

variable {n : ℕ}

def indicator (f : BooleanFunction n) (x : BitString n) : ℤ :=
  if f x then 1 else 0

def supportCoeff (f : BooleanFunction n) (w : BitString n) : ℤ :=
  ∑ x, indicator f x * chi w x

theorem supportCoeff_eq (f : BooleanFunction n) (w : BitString n) :
    supportCoeff f w = ∑ x ∈ Quantum.accepting f, chi w x := by
  simp [supportCoeff,indicator,Quantum.accepting,sum_filter]

theorem support_inversion (f : BooleanFunction n) (x : BitString n) :
    ∑ w, supportCoeff f w * chi w x = (2 : ℤ)^n * indicator f x := by
  simp only [supportCoeff,sum_mul]
  rw [sum_comm]
  have he (y : BitString n) : ∑ w, indicator f y * chi w y * chi w x =
      indicator f y * (if y = x then (2 : ℤ)^n else 0) := by
    rw [← orthogonality,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [chi_comm w y,chi_comm w x,mul_assoc]
  simp [he,mul_ite]
  rw [mul_comm]

theorem pair_transform (f : BooleanFunction n) (w : BitString n) :
    ∑ v, (pairCount f v : ℤ) * chi w v = supportCoeff f w ^ 2 := by
  have he (v : BitString n) : (pairCount f v : ℤ) =
      ∑ x, indicator f x * indicator f (shift v x) := by
    simp [pairCount,indicator,← ite_and,and_comm]
  rw [sq,supportCoeff,sum_mul]
  simp only [he,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply Fintype.sum_equiv (translate x)
  intro v
  rw [translate_apply,chi_shift,shift_comm v x]
  calc
    _ = indicator f x * indicator f (shift x v) * chi w v * (chi w x * chi w x) := by
      rw [chi_mul_self,mul_one]
    _ = _ := by ring

/-- Bitwise XOR of the accepting inputs. -/
def center (f : BooleanFunction n) : BitString n :=
  fun i => decide ((∏ x ∈ Quantum.accepting f, zs (x i)) = -1)

theorem center_sign (f : BooleanFunction n) (i : Fin n) :
    zs (center f i) = ∏ x ∈ Quantum.accepting f, zs (x i) := by
  have he : (∏ x ∈ Quantum.accepting f, zs (x i)) ^ 2 = 1 := by
    rw [← prod_pow]
    simp
  rcases sq_eq_one_iff.mp he with hh|hh <;> simp [center,hh]

theorem center_chi (f : BooleanFunction n) (w : BitString n) :
    chi w (center f) = ∏ x ∈ Quantum.accepting f, chi w x := by
  simp only [chi]
  rw [prod_comm (s := Quantum.accepting f)]
  apply prod_congr rfl
  intro i _
  cases hi : w i <;> simp [center_sign]

def centered (f : BooleanFunction n) : BooleanFunction n := fun x => f (shift (center f) x)

theorem centered_translate (f : BooleanFunction n) : IsTranslate (centered f) f := ⟨_,rfl⟩

theorem centered_coeff (f : BooleanFunction n) (w : BitString n) :
    supportCoeff (centered f) w = supportCoeff f w * chi w (center f) := by
  rw [supportCoeff,supportCoeff,sum_mul]
  apply Fintype.sum_equiv (translate (center f))
  intro x
  rw [translate_apply,chi_shift,mul_assoc,mul_right_comm (chi w (center f)),chi_mul_self,one_mul]
  rfl

theorem centered_sq (f : BooleanFunction n) (w : BitString n) :
    supportCoeff (centered f) w ^ 2 = ∑ v, (pairCount f v : ℤ) * chi w v := by
  rw [centered_coeff,mul_pow,chi_sq,mul_one,pair_transform]

def negativeCount (f : BooleanFunction n) (w : BitString n) : ℕ :=
  #{x ∈ Quantum.accepting f | chi w x = -1}

theorem negativeCount_le (f : BooleanFunction n) (w : BitString n) :
    negativeCount f w ≤ Phase.count f := card_filter_le _ _

theorem centered_formula (f : BooleanFunction n) (w : BitString n) :
    supportCoeff (centered f) w =
      ((Phase.count f : ℤ) - 2 * negativeCount f w) * (-1)^negativeCount f w := by
  have he (x : BitString n) : chi w x = 1 - 2 * (if chi w x = -1 then 1 else 0) := by
    rcases sq_eq_one_iff.mp (chi_sq w x) with h|h <;> rw [h] <;> decide
  have hp (x : BitString n) : chi w x = if chi w x = -1 then (-1:ℤ) else 1 := by
    rcases sq_eq_one_iff.mp (chi_sq w x) with h|h <;> rw [h] <;> decide
  rw [centered_coeff,supportCoeff_eq,center_chi]
  congr 1
  · rw [sum_congr rfl (fun x _ => he x)]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_boole,
      Phase.count,negativeCount]
  rw [negativeCount,← prod_const,prod_filter]
  exact prod_congr rfl fun x _ => hp x

end QGCT.Masking
