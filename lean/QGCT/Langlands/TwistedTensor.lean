module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Permutation-twisted tensor products in finite dimensions

Given a finite family of matrices and a permutation of the tensor slots,
the entry at `(x,y)` is the product of the entries `A i (x i) (y (σ i))`.
Thus `σ` sends each output slot to its input slot. We prove the composition
law, functoriality under local changes of basis, and the trace identity
for a single cycle. These are finite linear-algebra identities.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.Langlands

variable {I X R : Type*} [Fintype I] [CommSemiring R]

/-- The tensor product with its input slots permuted by `σ`. -/
def twistedTensor (σ : Equiv.Perm I) (A : I → Matrix X X R) :
    Matrix (I → X) (I → X) R :=
  Matrix.of fun x y => ∏ i, A i (x i) (y (σ i))

@[simp] theorem twistedTensor_apply (σ : Equiv.Perm I) (A : I → Matrix X X R)
    (x y : I → X) :
    twistedTensor σ A x y = ∏ i, A i (x i) (y (σ i)) := rfl

section Composition

variable [DecidableEq I] [Fintype X]

/-- Composition uses a different local matrix in the second family when
the first operator permutes slots. -/
theorem twistedTensor_mul (σ τ : Equiv.Perm I) (A B : I → Matrix X X R) :
    twistedTensor σ A * twistedTensor τ B =
      twistedTensor (τ * σ) (fun i => A i * B (σ i)) := by
  ext x y
  simp only [Matrix.mul_apply, twistedTensor_apply, Equiv.Perm.mul_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl X)) _ _ ?_
  intro z
  rw [← Equiv.prod_comp σ (fun i => B i (z i) (y (τ i))), ← prod_mul_distrib]
  rfl

variable [DecidableEq X]

omit [DecidableEq I] [Fintype X] in
@[simp] theorem twistedTensor_one :
    twistedTensor (1 : Equiv.Perm I) (fun _ => (1 : Matrix X X R)) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix X X R) (x i) (y i)) = _
  by_cases hxy : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    rw [Matrix.one_apply, ite_eq_right hxy]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- The usual tensor product gives a bundled representation of the product
of general linear groups. -/
def tensorGL : (I → GL X R) →* GL (I → X) R :=
  MonoidHom.toHomUnits (G := I → GL X R) (M := Matrix (I → X) (I → X) R)
    { toFun := fun u => twistedTensor 1 (fun i => (u i).val)
      map_one' := twistedTensor_one
      map_mul' := fun u v => by
        rw [twistedTensor_mul, one_mul]
        rfl }

@[simp] theorem tensorGL_val (u : I → GL X R) :
    (tensorGL u).val = twistedTensor 1 fun i => (u i).val := rfl

/-- A family of changes of basis transports a twisted tensor when the input
basis for slot `i` is taken from slot `σ i`. -/
theorem tensorGL_intertwines (σ : Equiv.Perm I) (u : I → GL X R)
    (A B : I → Matrix X X R) (h : ∀ i, (u i).val * A i = B i * (u (σ i)).val) :
    (tensorGL u).val * twistedTensor σ A = twistedTensor σ B * (tensorGL u).val := by
  rw [tensorGL_val, twistedTensor_mul, twistedTensor_mul, one_mul, mul_one]
  exact congrArg (twistedTensor σ) (funext h)

theorem trace_twistedTensor_of_intertwines (σ : Equiv.Perm I) (u : I → GL X R)
    (A B : I → Matrix X X R) (h : ∀ i, (u i).val * A i = B i * (u (σ i)).val) :
    (twistedTensor σ A).trace = (twistedTensor σ B).trace := by
  rw [← Matrix.trace_units_conj (tensorGL u), tensorGL_intertwines σ u A B h,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end Composition

section Cycle

variable [Fintype X] [DecidableEq X]

/-- Expand a nonempty ordered matrix product by its internal basis indices.
The endpoints remain fixed. -/
theorem matrix_product_paths {n : ℕ} (A : Fin (n + 1) → Matrix X X R) (a b : X) :
    (List.ofFn A).prod a b =
      ∑ z : Fin n → X, ∏ i : Fin (n + 1),
        A i (Fin.cons (α := fun _ => X) a z i) (Fin.snoc (α := fun _ => X) z b i) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A cycle contracts an entire tensor product to the trace of one matrix
word, in the direction of the slot permutation. -/
theorem trace_twistedTensor_rotate {n : ℕ} (A : Fin (n + 1) → Matrix X X R) :
    (twistedTensor (finRotate (n + 1)) A).trace = (List.ofFn A).prod.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, twistedTensor_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [matrix_product_paths]
  simp only [Fin.consEquiv_apply, Fin.snoc_eq_cons_rotate]

end Cycle

end QGCT.Langlands
