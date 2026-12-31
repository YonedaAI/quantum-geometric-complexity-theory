module

public import QGCT.Masking.Translation
public import Mathlib.FieldTheory.Finite.Extension

/-!
# A binary field word and its coordinate bits

We use an arbitrary basis of a degree-`m` finite extension of the
two-element field. A word uses precisely `m` bits. Field addition
is bitwise XOR in this basis.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField

/-- Identify a Boolean bit with a binary scalar. -/
def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv := by decide
  right_inv := by decide

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_zero : bit.symm 0 = false := rfl
@[simp] theorem bit_one : bit.symm 1 = true := rfl

theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by decide +revert

theorem bit_add (a b : ZMod 2) : bit.symm (a + b) = (bit.symm a ^^ bit.symm b) := by
  decide +revert

theorem bit_mul (a b : ZMod 2) : bit.symm (a * b) = (bit.symm a && bit.symm b) := by
  decide +revert

variable {m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

abbrev BinaryBasis (m : ℕ) (K : Type*) [Field K] [Algebra (ZMod 2) K] :=
  Module.Basis (Fin m) (ZMod 2) K

/-- A concrete field instance in every positive width. -/
abbrev WordField (m : ℕ) [NeZero m] := Extension (ZMod 2) 2 m

def wordBasis (m : ℕ) [NeZero m] : BinaryBasis m (WordField m) :=
  Module.finBasisOfFinrankEq _ _ (by simpa using finrank_zmod_extension (ZMod 2) 2 m)

variable (b : BinaryBasis m K)

def encode : BitString m ≃ K :=
  (Equiv.piCongrRight (fun _ : Fin m => bit)).trans b.equivFun.symm.toEquiv

/-- Read one field coordinate. -/
def coord (i : Fin m) (x : K) : Bool := bit.symm (b.repr x i)

@[simp] theorem coord_encode (i : Fin m) (x : BitString m) :
    coord b i (encode b x) = x i := by
  change bit.symm (b.equivFun (b.equivFun.symm (fun j => bit (x j))) i) = _
  rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem encode_shift (a x : BitString m) :
    encode b (shift a x) = encode b x + encode b a := by
  apply b.equivFun.injective
  rw [map_add]
  funext i
  change b.equivFun (b.equivFun.symm (fun j => bit (shift a x j))) i =
    b.equivFun (b.equivFun.symm (fun j => bit (x j))) i +
      b.equivFun (b.equivFun.symm (fun j => bit (a j))) i
  simp only [LinearEquiv.apply_symm_apply, shift, bit_xor]

@[simp] theorem encode_zero : encode b (fun _ => false) = 0 := by
  apply b.equivFun.injective
  rw [map_zero]
  change b.equivFun (b.equivFun.symm (fun _ => bit false)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem coord_zero (i : Fin m) : coord b i 0 = false := by simp [coord]

theorem coord_add (i : Fin m) (x y : K) :
    coord b i (x + y) = (coord b i x ^^ coord b i y) := by
  simp [coord, bit_add]

/-- Every bit can be prescribed at the chosen coordinate. -/
def setCoord (i : Fin m) (v : Bool) : K := if v then b i else 0

@[simp] theorem coord_setCoord (i : Fin m) (v : Bool) : coord b i (setCoord b i v) = v := by
  cases v <;> simp [coord, setCoord, Module.Basis.repr_self]

end QGCT.Masking
