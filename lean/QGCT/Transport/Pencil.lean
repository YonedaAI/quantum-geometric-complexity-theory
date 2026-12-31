module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Simultaneous regularization of forward and reverse maps
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J K Ω : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A pair of possibly singular intertwiners will be
used to match a prescribed subspace. Only two exceptional spectra matter. -/
theorem avoid [Infinite K] (A B : Matrix I I K) :
    ∃ t : K, t ≠ 0 ∧ IsUnit (t • (1 : Matrix I I K) - A) ∧
      IsUnit (t • B - 1) := by
  have h : (Inv.inv ⁻¹' spectrum K B).Finite :=
    B.finite_spectrum.preimage inv_injective.injOn
  obtain ⟨t,ht⟩ := ((A.finite_spectrum.union h).insert 0).exists_notMem
  have he : t ≠ 0 := fun eq => ht (Or.inl eq)
  have ha : t ∉ spectrum K A := fun z => ht (Or.inr (Or.inl z))
  have hb : t⁻¹ ∉ spectrum K B := fun z => ht (Or.inr (Or.inr z))
  refine ⟨t,he,?_,?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp ha
  · have hx := (IsUnit.map (algebraMap K (Matrix I I K))
        (isUnit_iff_ne_zero.mpr he)).mul (spectrum.notMem_iff.mp hb)
    rw [mul_sub, ← map_mul, mul_inv_cancel₀ he, map_one] at hx
    simpa only [neg_sub, Algebra.smul_def] using hx.neg

/-- Both matrices in the pencil are invertible for a common parameter.
The seed R is the only given invertible matrix. -/
theorem regularize [Infinite K] (R : GL I K) (A B : Matrix I I K) :
    ∃ (t : K) (L M : GL I K), L.val = t • R.val - A ∧ M.val = t • (R.val * B) - 1 := by
  obtain ⟨t,_,hL,hM⟩ := avoid (A * (R⁻¹).val) (R.val * B)
  have h := hL.mul R.isUnit
  rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, Units.inv_mul, mul_one] at h
  obtain ⟨L,hl⟩ := h
  obtain ⟨M,hm⟩ := hM
  exact ⟨t,L,M,hl,hm⟩
end QGCT.Transport
