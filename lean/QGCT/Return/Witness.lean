module

public import QGCT.Return.Price

/-!
# A unitary, copy-preserving optimum for the full return
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

theorem adjoint_basis (σ : Equiv.Perm I) :
    (basisPerm ℂ σ).valᴴ = (basisPerm ℂ σ.symm).val := by
  ext i j
  simp only [conjTranspose_apply,basisPerm_val,basisMap_apply]
  by_cases h : j=σ i
  · subst j
    simp
  have he : i ≠ σ.symm j := fun hi => h (by simp [hi])
  simp [h,he]

theorem unitary_basis (σ : Equiv.Perm I) :
    (basisPerm ℂ σ).valᴴ * (basisPerm ℂ σ).val = 1 := by
  rw [adjoint_basis,← Units.val_mul,← map_mul]
  change (basisPerm ℂ (σ⁻¹ * σ)).val = _
  rw [inv_mul_cancel,map_one]
  rfl

variable [Fintype X] [DecidableEq X] {D : Network α X} {s z : X} {S : Set α}

theorem realizes (D : Network α X) (s z : X) (S : Set α) :
    ∃ σ : Equiv.Perm (Sites D z),
      let U := basisPerm ℂ σ
      Respects D s z S U ∧ U.val^(lap D z + lap D z) = 1 ∧
      (residual D z U).rank = if z ∈ reach S D {s} then 0 else lap D z := by
  obtain ⟨σ,hs,hp,hr⟩ := permutation_optimum D s z S
  have hu : Respects D s z S (basisPerm ℂ σ) := hs
  refine ⟨σ,hu,hp,?_⟩
  have ht := shift hu
  rw [hr,Nat.mul_add] at ht
  have hv : (residual D z (basisPerm ℂ σ)).rank = lap D z *
      (if z ∈ reach S D {s} then 0 else 1) := by omega
  rw [hv]
  split <;> simp

theorem governs {U : GL (Sites D z) ℂ} (hu : Respects D s z S U) :
    Graded (L:=lap D z) Prod.fst U.val := cylinder_grade hu

theorem first_trace {U : GL (Sites D z) ℂ} (hu : Respects D s z S U) {i : ℕ}
    (hi : 0 < i) (hj : i < lap D z) : (U.val^i).trace = 0 :=
  vanishes (governs hu) (Nat.not_dvd_of_pos_of_lt hi hj)
end QGCT.Return
