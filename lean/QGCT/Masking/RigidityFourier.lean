module

public import QGCT.Masking.RigidityBound
public import QGCT.Masking.OddCounting

/-!
# Integer Walsh characters and translated sign moments

All transforms here are unnormalized. The integer form of each moment
maps to the real sign tensor used for the circuit bounds. Fourier
transformation in the separate slots recovers a product of coefficients
when the corresponding product of characters is trivial.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {n ℓ : ℕ}

def zs (c : Bool) : ℤ := if c then -1 else 1

@[simp] theorem zs_false : zs false = 1 := rfl
@[simp] theorem zs_true : zs true = -1 := rfl

theorem zs_injective : Function.Injective zs := by
  intro a b
  cases a <;> cases b <;> decide

@[simp] theorem zs_sq (a : Bool) : zs a ^ 2 = 1 := by cases a <;> decide
@[simp] theorem zs_mul_self (a : Bool) : zs a * zs a = 1 := by rw [← sq,zs_sq]

theorem zs_xor (a b : Bool) : zs (a ^^ b) = zs a * zs b := by
  cases a <;> cases b <;> decide

@[simp] theorem zs_cast (a : Bool) : (zs a : ℝ) = sign a := by
  cases a <;> simp [sign]

def translate (a : BitString n) : Equiv.Perm (BitString n) :=
  Function.Involutive.toPerm (shift a) (fun x => by funext; simp [shift])

@[simp] theorem translate_apply (a x : BitString n) : translate a x = shift a x := rfl

def chi (w x : BitString n) : ℤ := ∏ i, zs (w i && x i)

theorem chi_comm (w x : BitString n) : chi w x = chi x w := by
  simp only [chi,Bool.and_comm]

theorem chi_shift (w a x : BitString n) : chi w (shift a x) = chi w a * chi w x := by
  have he (b u v : Bool) : zs (b && (u ^^ v)) = zs (b && v) * zs (b && u) := by
    cases b <;> cases u <;> cases v <;> decide
  simp only [chi,shift,he,prod_mul_distrib]

@[simp] theorem chi_origin (w : BitString n) : chi w (fun _ => false) = 1 := by
  simp [chi]

@[simp] theorem chi_sq (w x : BitString n) : chi w x ^ 2 = 1 := by
  rw [chi,← prod_pow]
  simp

@[simp] theorem chi_mul_self (w x : BitString n) : chi w x * chi w x = 1 := by
  rw [← sq,chi_sq]

theorem orthogonality (v w : BitString n) :
    ∑ x, chi v x * chi w x = if v = w then (2 : ℤ)^n else 0 := by
  have he (a b : Bool) :
      ∑ t : Bool, zs (a && t) * zs (b && t) = if a = b then (2 : ℤ) else 0 := by
    cases a <;> cases b <;> decide
  have hh := Fintype.prod_sum (fun (i : Fin n) (t : Bool) => zs (v i && t) * zs (w i && t))
  simp only [chi,← prod_mul_distrib]
  rw [← hh]
  simp only [he,prod_ite_zero]
  simp [funext_iff]

def coeff (f : BooleanFunction n) (w : BitString n) : ℤ := ∑ x, zs (f x) * chi w x

theorem inversion (f : BooleanFunction n) (x : BitString n) :
    ∑ w, coeff f w * chi w x = (2 : ℤ)^n * zs (f x) := by
  simp only [coeff,sum_mul]
  rw [sum_comm]
  have he (y : BitString n) : ∑ w, zs (f y) * chi w y * chi w x =
      zs (f y) * (if y = x then (2 : ℤ)^n else 0) := by
    rw [← orthogonality,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [chi_comm w y,chi_comm w x,mul_assoc]
  simp [he,mul_ite]
  rw [mul_comm]

theorem coeff_translate (f : BooleanFunction n) (w a : BitString n) :
    ∑ x, zs (f (shift a x)) * chi w x = coeff f w * chi w a := by
  rw [coeff,sum_mul]
  apply Fintype.sum_equiv (translate a)
  intro x
  rw [translate_apply,chi_shift,mul_assoc,mul_right_comm (chi w a),chi_mul_self,one_mul]

def zmoment (f : BooleanFunction n) (xs : Fin ℓ → BitString n) : ℤ :=
  ∑ a, ∏ i, zs (f (shift a (xs i)))

@[simp] theorem zmoment_cast (f : BooleanFunction n) (xs : Fin ℓ → BitString n) :
    (zmoment f xs : ℝ) = moment f xs := by
  simp [zmoment,moment]

theorem tensor_coeff (f : BooleanFunction n) (w : Fin ℓ → BitString n)
    (hw : ∀ a, ∏ i, chi (w i) a = 1) :
    ∑ xs, zmoment f xs * ∏ i, chi (w i) (xs i) = (2 : ℤ)^n * ∏ i, coeff f (w i) := by
  simp only [zmoment,sum_mul]
  rw [sum_comm]
  have he (a : BitString n) : ∑ xs : Fin ℓ → BitString n,
      (∏ i, zs (f (shift a (xs i)))) * ∏ i, chi (w i) (xs i) =
        ∏ i, coeff f (w i) := by
    have hh := Fintype.prod_sum (fun i x => zs (f (shift a x)) * chi (w i) x)
    simp only [prod_mul_distrib,coeff_translate,hw,mul_one] at hh
    exact hh.symm
  simp [he,BitString]

end Rigidity

end QGCT.Masking
