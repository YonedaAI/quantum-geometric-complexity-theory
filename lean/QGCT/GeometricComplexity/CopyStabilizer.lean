module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Rigidity of the basis-copying tensor

The copying operation is a linear map from a space with basis indexed by `X`
to its tensor square. It duplicates the basis index, without attempting to
clone an arbitrary vector. We work in coordinates so that its covariance
condition is a literal Kronecker-product matrix identity.

Over a domain an intertwiner with no zero columns comes from a unique map
of basis sets. In particular the stabilizer in GL is the symmetric group.
The proof does not require characteristic zero, or even finiteness in the
entrywise part of the argument.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Kronecker

namespace QGCT.GeometricComplexity

variable {X Y Z : Type*} {R : Type*}

section Basis

/-- Linearize a map of basis indices using the convention `eₓ ↦ e_(f x)`. -/
def basisMap (R : Type*) [Zero R] [One R] [DecidableEq Y] (f : X → Y) :
    Matrix Y X R :=
  Matrix.of fun y x => if y = f x then 1 else 0

@[simp] theorem basisMap_apply [Zero R] [One R] [DecidableEq Y] (f : X → Y) (y : Y) (x : X) :
    basisMap R f y x = if y = f x then 1 else 0 := rfl

theorem basisMap_injective [Zero R] [One R] [NeZero (1 : R)] [DecidableEq Y] :
    Function.Injective (basisMap R : (X → Y) → Matrix Y X R) := by
  intro f g h
  funext x
  by_contra hne
  have he := congrArg (fun A : Matrix Y X R => A (f x) x) h
  simp [hne] at he

@[simp] theorem basisMap_id [Zero R] [One R] [DecidableEq X] :
    basisMap R (id : X → X) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp] theorem mul_basisMap_apply [Semiring R] [Fintype Y] [DecidableEq Y]
    (A : Matrix Z Y R) (f : X → Y) (z : Z) (x : X) :
    (A * basisMap R f) z x = A z (f x) := by
  simp [Matrix.mul_apply, mul_ite]

@[simp] theorem basisMap_mul [Semiring R] [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    basisMap R g * basisMap R f = basisMap R (g ∘ f) := by
  ext i j
  simp

/-- The fanout tensor, mapping `eₓ` to `eₓ ⊗ eₓ`. -/
def copyTensor (R X : Type*) [Zero R] [One R] [DecidableEq X] : Matrix (X × X) X R :=
  basisMap R fun x => (x, x)

/-- A matrix intertwines the two copying operations. -/
def PreservesCopy [Semiring R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix Y X R) : Prop :=
  (A ⊗ₖ A) * copyTensor R X = copyTensor R Y * A

theorem preservesCopy_iff_entries [Semiring R] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Matrix Y X R) :
    PreservesCopy A ↔ ∀ (i j : Y) (x : X), A i x * A j x = if i = j then A i x else 0 := by
  have rhs (i j : Y) (x : X) :
      (copyTensor R Y * A) (i, j) x = if i = j then A i x else 0 := by
    simp only [copyTensor, Matrix.mul_apply, basisMap_apply, Prod.mk.injEq, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  constructor
  · intro h i j x
    have he := congrArg (fun M : Matrix (Y × Y) X R => M (i, j) x) h
    rw [rhs] at he
    simpa [copyTensor, kronecker_apply] using he
  · intro h
    apply Matrix.ext
    rintro ⟨i,j⟩ x
    rw [rhs]
    simpa [copyTensor, kronecker_apply] using h i j x

theorem preservesCopy_basisMap [Semiring R] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y) :
    PreservesCopy (basisMap R f) := by
  rw [preservesCopy_iff_entries]
  intro i j x
  by_cases hi : i = f x
  · subst i
    simp [eq_comm]
  · simp [hi]

/-- Copy preservation forces every nonzero column to be a basis vector.
This entrywise statement also applies to infinite index sets. -/
theorem basisMap_of_entries [Semiring R] [IsDomain R] [DecidableEq Y]
    (A : Matrix Y X R) (hnz : ∀ x, ∃ i, A i x ≠ 0)
    (h : ∀ (i j : Y) (x : X), A i x * A j x = if i = j then A i x else 0) :
    ∃! f : X → Y, A = basisMap R f := by
  choose f hf using hnz
  have he : A = basisMap R f := by
    ext i x
    apply mul_left_cancel₀ (hf x)
    rw [h, basisMap_apply]
    by_cases hi : i = f x
    · subst i
      simp
    · simp [hi, Ne.symm hi]
  exact ⟨f, he, fun g hg => basisMap_injective (hg.symm.trans he)⟩

/-- The nonzero-column assumption is necessary, since the zero map
intertwines copy as well. -/
theorem preservesCopy_iff_unique_basisMap [Semiring R] [IsDomain R]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix Y X R) (hnz : ∀ x, ∃ i, A i x ≠ 0) :
    PreservesCopy A ↔ ∃! f : X → Y, A = basisMap R f := by
  constructor
  · intro h
    exact basisMap_of_entries A hnz ((preservesCopy_iff_entries _).mp h)
  · rintro ⟨f, rfl, _⟩
    exact preservesCopy_basisMap f

end Basis

section Stabilizer

variable [Fintype X] [DecidableEq X] [Semiring R]

/-- The permutation representation in the column convention. -/
def basisPerm (R : Type*) [Semiring R] : Equiv.Perm X →* GL X R :=
  MonoidHom.toHomUnits (M := Matrix X X R) (G := Equiv.Perm X)
    { toFun := fun σ => basisMap R σ
      map_one' := basisMap_id
      map_mul' := fun σ τ => (basisMap_mul σ τ).symm }

@[simp] theorem basisPerm_val (σ : Equiv.Perm X) :
    (basisPerm R σ).val = basisMap R σ := rfl

theorem basisPerm_injective [Nontrivial R] :
    Function.Injective (basisPerm R (X := X)) := by
  intro σ τ he
  apply Equiv.ext
  exact congrFun (basisMap_injective (R := R) (a₁ := ⇑σ) (a₂ := ⇑τ)
    (congrArg Units.val he))

theorem nonzero_column (g : GL X R) [Nontrivial R] (x : X) : ∃ i, g.val i x ≠ 0 := by
  by_contra! h
  have he := congrArg (fun A : Matrix X X R => A x x) g.inv_mul
  simp [Matrix.mul_apply, h] at he

theorem injective_of_basisMap_unit [Nontrivial R] (g : GL X R)
    (f : X → X) (hf : g.val = basisMap R f) : Function.Injective f := by
  intro x y hxy
  have he : (1 : Matrix X X R) x x = (1 : Matrix X X R) x y := by
    rw [← g.inv_mul, hf, mul_basisMap_apply, mul_basisMap_apply, hxy]
  by_contra hne
  simp [hne] at he

/-- Exact classification of invertible intertwiners. -/
theorem preservesCopy_iff_basisPerm [IsDomain R] (g : GL X R) :
    PreservesCopy g.val ↔ ∃! σ : Equiv.Perm X, g = basisPerm R σ := by
  constructor
  · intro h
    obtain ⟨f, hf, _⟩ := (preservesCopy_iff_unique_basisMap g.val (nonzero_column g)).mp h
    let σ := Equiv.ofBijective f (injective_of_basisMap_unit g f hf).bijective_of_finite
    have he : g = basisPerm R σ := Units.ext hf
    exact ⟨σ, he, fun τ ht => basisPerm_injective (ht.symm.trans he)⟩
  · rintro ⟨σ, rfl, _⟩
    exact preservesCopy_basisMap σ

/-- Transport a tensor with two output legs and one input leg. -/
def transportCopy (g : GL X R) (T : Matrix (X × X) X R) : Matrix (X × X) X R :=
  (g.val ⊗ₖ g.val) * T * (g⁻¹).val

theorem transportCopy_eq_iff (g : GL X R) (T : Matrix (X × X) X R) :
    transportCopy g T = T ↔ (g.val ⊗ₖ g.val) * T = T * g.val := by
  constructor
  · intro h
    have he := congrArg (fun A : Matrix (X × X) X R => A * g.val) h
    simpa only [transportCopy, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] using he
  · intro h
    rw [transportCopy, h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

@[simp] theorem transportCopy_one (T : Matrix (X × X) X R) :
    transportCopy 1 T = T := by
  simp [transportCopy]

/-- Over a commutative base this transport is a group action. -/
theorem transportCopy_mul {K : Type*} [CommSemiring K] (g h : GL X K)
    (T : Matrix (X × X) X K) :
    transportCopy (g * h) T = transportCopy g (transportCopy h T) := by
  simp only [transportCopy, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_kronecker_mul,
    Matrix.mul_assoc]

/-- The permutation subgroup, which over any domain is the full stabilizer of fanout. -/
def copyStabilizer (R X : Type*) [Semiring R] [Fintype X] [DecidableEq X] :
    Subgroup (GL X R) :=
  (basisPerm R).range

theorem mem_copyStabilizer_iff [IsDomain R] (g : GL X R) :
    g ∈ copyStabilizer R X ↔ transportCopy g (copyTensor R X) = copyTensor R X := by
  rw [transportCopy_eq_iff]
  change _ ↔ PreservesCopy g.val
  rw [preservesCopy_iff_basisPerm]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl, fun τ ht => basisPerm_injective ht.symm⟩
  · rintro ⟨σ, rfl, _⟩
    exact ⟨σ, rfl⟩

/-- Every copy symmetry is a unique permutation, compatibly with multiplication. -/
noncomputable def copyStabilizerEquiv [IsDomain R] :
    Equiv.Perm X ≃* copyStabilizer R X :=
  MonoidHom.ofInjective basisPerm_injective

end Stabilizer

end QGCT.GeometricComplexity
