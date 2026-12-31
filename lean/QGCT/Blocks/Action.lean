module

public import QGCT.Blocks.Coordinates

/-!
# Left multiplication in four directions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

variable (x : ℕ → ℝ) (k : ℕ)

theorem axis0 : coordinate x k 0 = Z x ^ k := by
  change 1 * Z x ^ k = _
  rw [one_mul]

theorem axis1 : coordinate x k 1 = J * Z x ^ k := rfl
theorem axis2 : coordinate x k 2 = B x * Z x ^ k := rfl
theorem axis3 : coordinate x k 3 = J * B x * Z x ^ k := rfl

theorem J0 : J * coordinate x k 0 = coordinate x k 1 := by rw [axis0,axis1]
theorem J1 : J * coordinate x k 1 = coordinate x k 0 := by
  rw [axis0,axis1,← mul_assoc,square,one_mul]
theorem J2 : J * coordinate x k 2 = coordinate x k 3 := by rw [axis2,axis3,mul_assoc]
theorem J3 : J * coordinate x k 3 = coordinate x k 2 := by
  rw [axis2,axis3,← mul_assoc,← mul_assoc,square,one_mul]

theorem swap : B x * J = (2 : ℂ) • Z x - J * B x :=
  eq_sub_of_add_eq (by rw [add_comm,clifford])

theorem B0 : B x * coordinate x k 0 = coordinate x k 2 := by rw [axis0,axis2]

theorem B1 : B x * coordinate x k 1 =
    (2 : ℂ) • coordinate x (k+1) 0 - coordinate x k 3 := by
  rw [axis1,axis0,axis3,← mul_assoc,swap,sub_mul,smul_mul_assoc,pow_succ']

theorem B2 (h : ∀ i, |x i| < 1) : B x * coordinate x k 2 = coordinate x k 0 := by
  rw [axis2,axis0,← mul_assoc,square_B x h,one_mul]

theorem B3 (h : ∀ i, |x i| < 1) : B x * coordinate x k 3 =
    (2 : ℂ) • coordinate x (k+1) 2 - coordinate x k 1 := by
  rw [axis3,axis2,axis1,← mul_assoc,← mul_assoc,swap,sub_mul,
    mul_assoc J (B x),square_B x h,mul_one,sub_mul,smul_mul_assoc,smul_mul_assoc,
    central,mul_assoc,pow_succ']

end QGCT.Blocks
