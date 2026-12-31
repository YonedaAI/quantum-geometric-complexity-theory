module

public import Cslib.Foundations.Data.BitString
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Translated sign moments

The same translation acts in every tensor slot. We omit the constant
normalization by the cube size, which is common to all functions of a
fixed arity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib

namespace QGCT.Masking

variable {n ℓ : ℕ}

/-- Bitwise translation, in the order translation followed by input. -/
def shift (a x : BitString n) : BitString n := fun i => x i ^^ a i

/-- Real sign of a Boolean value. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- A single entry of the unnormalized order-`ℓ` translated sign tensor. -/
def moment (f : BooleanFunction n) (xs : Fin ℓ → BitString n) : ℝ :=
  ∑ a, ∏ i, sign (f (shift a (xs i)))

/-- Equality at every order up to the specified bound, including order zero. -/
def Agreement (f g : BooleanFunction n) (k : ℕ) : Prop :=
  ∀ ℓ ≤ k, ∀ xs : Fin ℓ → BitString n, moment f xs = moment g xs

end QGCT.Masking
