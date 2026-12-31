module

public import QGCT.Langlands.ArithmeticMatrix
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Constant-field Galois parameters

For a finite field `k` and its chosen extension of degree `m`, arithmetic
Frobenius generates the Galois group. A representation is specified
uniquely by a matrix whose `m`-th power is the identity. The element at
a closed point of degree `d` raises constants to the cardinality of that
point's residue field. Its Euler determinant enters the affine product.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m]

/-- Arithmetic Frobenius relative to the base field. -/
abbrev frob : Gal(Extension k p m / k) := Extension.frob k p m

theorem frob_order : orderOf (frob k p m) = m := by
  have he := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k (Extension k p m)
  rw [finrank_extension] at he
  convert he using 1
  congr 1
  ext x
  simp only [frob, Extension.frob_apply, coe_frobeniusAlgEquivOfAlgebraic, Fintype.card_eq_nat_card]

theorem frob_generates (g : Gal(Extension k p m / k)) :
    g ∈ Subgroup.zpowers (frob k p m) := by
  obtain ⟨i,_,rfl⟩ := Extension.exists_frob_pow_eq k p m g
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i

/-- The arithmetic Frobenius of this constant extension at a finite place. -/
def localFrob (P : Place k) : Gal(Extension k p m / k) :=
  frob k p m ^ degree P

theorem localFrob_apply (P : Place k) (x : Extension k p m) :
    localFrob k p m P x = x ^ Nat.card (AdjoinRoot P.val) := by
  rw [localFrob, frob, Extension.frob_iterate_apply, residue_card]

theorem localFrob_order (P : Place k) :
    orderOf (localFrob k p m P) = m / Nat.gcd m (degree P) := by
  rw [localFrob, orderOf_pow, frob_order]

theorem localFrob_eq_one_iff (P : Place k) : localFrob k p m P = 1 ↔ m ∣ degree P := by
  rw [localFrob, ← orderOf_dvd_iff_pow_eq_one, frob_order]

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Realize any complex invertible matrix of order dividing `m` as the
Frobenius image of the degree-`m` constant-field extension. -/
def parameter (A : GL W ℂ) (ha : A ^ m = 1) : Gal(Extension k p m / k) →* GL W ℂ :=
  monoidHomOfForallMemZpowers (frob_generates k p m) (g' := A)
    (by rw [frob_order]; exact orderOf_dvd_of_pow_eq_one ha)

@[simp] theorem parameter_frob (A : GL W ℂ) (ha : A ^ m = 1) :
    parameter k p m A ha (frob k p m) = A :=
  monoidHomOfForallMemZpowers_apply_gen _ _

@[simp] theorem parameter_localFrob (A : GL W ℂ) (ha : A ^ m = 1) (P : Place k) :
    parameter k p m A ha (localFrob k p m P) = A ^ degree P := by
  rw [localFrob, map_pow, parameter_frob]

/-- No extra choice is needed once the generator image has been fixed. -/
theorem parameter_unique (A : GL W ℂ) (ha : A ^ m = 1)
    (ρ : Gal(Extension k p m / k) →* GL W ℂ) :
    ρ = parameter k p m A ha ↔ ρ (frob k p m) = A := by
  rw [MonoidHom.eq_iff_eq_on_generator (frob_generates k p m), parameter_frob]

/-- The exact affine product for every finite constant-field representation
of arbitrary dimension. -/
theorem affine_parameter_hasProd (ρ : Gal(Extension k p m / k) →* GL W ℂ) :
    HasProd (fun P : Place k => inverseFactor (ρ (localFrob k p m P)).val (degree P))
      (affineDenominator (Nat.card k) (ρ (frob k p m)).val) := by
  simp only [localFrob, map_pow, Units.val_pow_eq_pow_val]
  exact affine_matrix_hasProd k _

end QGCT.Langlands.Arithmetic
