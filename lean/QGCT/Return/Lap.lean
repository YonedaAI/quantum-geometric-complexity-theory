module

public import QGCT.Return.Grade

/-!
# Periods of the return maps with a single seam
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

variable (D : Network α X) (π : Equiv.Perm X)

theorem forward (i : Fin (D.length+1)) (x : X) :
    (cylinder D π ^ i.val) (0,x) = (i,x) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ',Equiv.Perm.mul_apply,ih]
    exact cylinder_step D π i.val i.isLt x

theorem full (i : Fin (D.length+1)) (x : X) :
    (cylinder D π ^ (D.length+1)) (i,x) = (i,π x) := by
  have hz : (cylinder D π ^ (D.length+1)) (0,x) = (0,π x) := by
    have he := forward D π (Fin.last _) x
    rw [Fin.val_last] at he
    rw [pow_succ',Equiv.Perm.mul_apply,he,cylinder_last]
  calc
    _ = (cylinder D π ^ (D.length+1)) ((cylinder D π ^ i.val) (0,x)) :=
      by rw [forward]
    _ = (cylinder D π ^ i.val) ((cylinder D π ^ (D.length+1)) (0,x)) := by
      rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_comm, pow_add,Equiv.Perm.mul_apply]
    _ = _ := by rw [hz,forward]

theorem closes (hπ : Function.Involutive π) :
    cylinder D π ^ ((D.length+1)+(D.length+1)) = 1 := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  rw [pow_add,Equiv.Perm.mul_apply,full,full,hπ]
  rfl

theorem bare :
    cylinder D 1 ^ (D.length+1) = 1 := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  exact full D 1 i x

theorem perm_clock (σ : Equiv.Perm I) (hs : σ^n=1) :
    (basisPerm ℂ σ.symm).val^n=1 := by
  have hp : σ.symm^n=1 := by
    change (σ⁻¹)^n=1
    rw [inv_pow,hs,inv_one]
  rw [← Units.val_pow_eq_pow_val,← map_pow,hp,map_one]
  rfl
end QGCT.Return
