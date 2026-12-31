module

public import QGCT.Masking.QueryVectorGLEigen
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Exact relative trace and spectral inequalities for arbitrary references
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable {A B : GL I ℂ} {D : Matrix I I ℂ} {q : ℝ}

theorem relative_trace (A : GL I ℂ) (h : EigenCap (A.inv * D) q) (hq : 0≤q) :
    ‖(Fintype.card I:ℂ) - (A.inv * D).trace‖ ≤ (A.val-D).rank * (1+q) := by
  have hr := h.sub_one.trace_rank (by positivity)
  rw [Matrix.trace_sub,Matrix.trace_one] at hr
  apply hr.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have hh := Matrix.rank_mul_le_right A.inv (A.val-D)
  rwa [mul_sub,A.inv_val] at hh

theorem LabelSupport.spectral (hA : LabelSupport F G A.val) (hD : Avoids F G D)
    (h : EigenCap (A.inv * D) q) (hq : 0≤q) :
    (Fintype.card I:ℝ) ≤ (A.val-D).rank * (1+q) := by
  have hV := hA.inv.multiply_avoids hD
  have hz : (A.inv*D).trace = 0 := sum_eq_zero (fun i _ => hV i i rfl)
  have hh := relative_trace A h hq
  rwa [hz,sub_zero,Complex.norm_natCast] at hh

open scoped ComplexOrder in
theorem EigenCap.unitary (hD : D ∈ Matrix.unitaryGroup I ℂ) : EigenCap D 1 := by
  have hh := Matrix.mem_unitaryGroup_iff'.mp hD
  rw [Matrix.star_eq_conjTranspose] at hh
  intro z x hx he
  have hp : star x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_star_self_eq_zero.mp h)
  have hz : star (z • x) ⬝ᵥ (z • x) = star x ⬝ᵥ x := by
    rw [← he,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
      hh,Matrix.one_mulVec]
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at hz
  have ht : star z * z = 1 := mul_right_cancel₀ hp (hz.trans (one_mul _).symm)
  have hm := congrArg norm ht
  rw [norm_mul,norm_star,norm_one] at hm
  nlinarith only [hm]

theorem unitary_inverse (h : A.val ∈ Matrix.unitaryGroup I ℂ) :
    A.inv ∈ Matrix.unitaryGroup I ℂ := by
  have hh := Matrix.mem_unitaryGroup_iff'.mp h
  have he : A.inv = star A.val := by
    calc
      _ = star A.val * A.val * A.inv := by rw [hh,one_mul]
      _ = _ := by rw [mul_assoc,A.val_inv,mul_one]
  rw [Matrix.mem_unitaryGroup_iff',he,star_star]
  exact Matrix.mem_unitaryGroup_iff.mp h

theorem LabelSupport.unitary_lower (hA : LabelSupport F G A.val) (hD : Avoids F G D)
    (ha : A.val ∈ Matrix.unitaryGroup I ℂ) (hd : D ∈ Matrix.unitaryGroup I ℂ) :
    Fintype.card I ≤ 2*(A.val-D).rank := by
  have hc := EigenCap.unitary (Submonoid.mul_mem _ (unitary_inverse ha) hd)
  have hh := hA.spectral hD hc zero_le_one
  rw [one_add_one_eq_two,mul_comm] at hh
  exact_mod_cast hh

theorem copy_unitary (hc : PreservesCopy A.val) :
    A.val ∈ Matrix.unitaryGroup I ℂ := by
  obtain ⟨π,rfl,_⟩ := (preservesCopy_iff_basisPerm A).mp hc
  have hh : star (basisPerm ℂ π).val = (basisPerm ℂ π⁻¹).val := by
    ext x y
    rw [basisPerm_val,basisPerm_val,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      basisMap_apply,basisMap_apply]
    have he : x=π⁻¹ y ↔ y=π x := by
      change x=π.symm y ↔ _
      rw [Equiv.eq_symm_apply,eq_comm]
    simp only [he]
    split <;> simp
  rw [Matrix.mem_unitaryGroup_iff',hh,map_inv]
  exact Units.inv_mul _

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
