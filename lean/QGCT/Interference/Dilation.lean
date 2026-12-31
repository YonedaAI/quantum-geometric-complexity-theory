module

public import QGCT.Interference.Single

/-!
# A rational unitary dilation with a single cyclic counter
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

open QGCT.GeometricComplexity
open scoped Kronecker
variable (h : ℕ)

abbrev Counter (h : ℕ) := Fin (h+1)

def advance := (basisPerm ℂ (finRotate (h+1))).val

theorem advance_unitary : (advance h)ᴴ * advance h = 1 := Return.unitary_basis _

def shift (g : Stage α X) : Matrix (Counter h × X) (Counter h × X) ℂ :=
  1 ⊗ₖ projection S g + advance h ⊗ₖ (1-projection S g)

theorem shift_unitary (g : Stage α X) : (shift S h g)ᴴ * shift S h g = 1 := by
  have hr : projection S g * (1 - projection S g) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,proj_square,sub_self]
  have hl : (1 - projection S g) * projection S g = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,proj_square,sub_self]
  have hp : (1 - projection S g) * (1 - projection S g) = 1 - projection S g := by
    rw [Matrix.mul_sub,Matrix.mul_one,hl,sub_zero]
  simp only [shift,conjTranspose_add,conjTranspose_kronecker,conjTranspose_one,adjoint,
    conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,←Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,proj_square,hl,hr,hp,advance_unitary,
    kronecker_zero,add_zero,zero_add,←kronecker_add,add_sub_cancel,one_kronecker_one]

theorem dilation_unitary (D : Network α X) :
    (transport (shift S h) D)ᴴ * transport (shift S h) D = 1 := by
  induction D with
  | nil => simp
  | cons g D ih =>
    rw [transport_cons,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (transport _ _)ᴴ,
      ih,Matrix.one_mul,shift_unitary]

theorem shift_entry (g : Stage α X) (i j : Counter h) (x y : X) :
    shift S h g (i,x) (j,y) =
      (if i = j then projection S g x y else 0) +
      (if i = finRotate (h+1) j then (1-projection S g) x y else 0) := by
  simp only [shift,Matrix.add_apply,kroneckerMap_apply,advance,basisPerm_val,basisMap_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]
end QGCT.Interference
