module

public import QGCT.Masking.QueryVectorGLCorner

/-!
# A forced eigenspace for every low-rank avoiding correction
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

namespace Corners

variable {M : Type*} [Fintype M] [DecidableEq M]
    {X : Matrix I M ℂ} {Y : Matrix M I ℂ} {A : Matrix I I ℂ}

theorem compressed (A : Matrix I I ℂ) (X : Matrix I M ℂ) (Y : Matrix M I ℂ)
    (he : 1-A=X*Y) {z : ℂ} (hz : z≠0) :
    Module.finrank ℂ (z • (1:Matrix M M ℂ)-Y*X).mulVecLin.ker ≤
      Module.finrank ℂ (Module.End.eigenspace A.mulVecLin (1-z)) := by
  let D := z • (1:Matrix M M ℂ)-Y*X
  have hh (x) (hx : x ∈ D.mulVecLin.ker) : z • x=Y *ᵥ X *ᵥ x := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hx
    unfold D at hx
    rwa [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero,
      ← Matrix.mulVec_mulVec] at hx
  have hp : ∀ x ∈ D.mulVecLin.ker, X.mulVecLin x ∈
      Module.End.eigenspace A.mulVecLin (1-z) := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      sub_smul,one_smul,← Matrix.mulVec_smul,hh x hx,Matrix.mulVec_mulVec (X *ᵥ x),← he,
      Matrix.sub_mulVec,Matrix.one_mulVec,sub_sub_cancel]
  have hi : Function.Injective (X.mulVecLin.restrict hp) := by
    intro x y he
    have h : X *ᵥ x.val=X *ᵥ y.val := congrArg Subtype.val he
    apply Subtype.ext
    apply smul_right_injective _ hz
    change z • x.val=z • y.val
    rw [hh _ x.property,hh _ y.property,h]
  exact LinearMap.finrank_le_finrank_of_injective hi

variable [Fintype J] [DecidableEq J]

theorem forced (ha : Avoids F F A) (he : 1-A=X*Y) (hJ : 0<Fintype.card J) :
    Fintype.card I + Fintype.card M ≤ Fintype.card J*Fintype.card M +
      Module.finrank ℂ (Module.End.eigenspace A.mulVecLin (1-Fintype.card J)) := by
  let D := ∑ j, reflected F X Y j
  have hk := compressed A X Y he (z:=(Fintype.card J:ℂ)) (by positivity)
  rw [← total F X Y] at hk
  have heq := D.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi] at heq
  have hd := dimension ha he
  have hs := QGCT.TensorPricing.rank_sum_le_sum_rank (reflected F X Y)
  unfold D at heq
  omega

end Corners

variable [Fintype J] [DecidableEq J] {A : GL I ℂ} {B : Matrix I I ℂ}

theorem LabelSupport.forced_eigenspace (ha : LabelSupport F G A.val) (hb : Avoids F G B)
    (hJ : 0<Fintype.card J) :
    Fintype.card I ≤ (Fintype.card J-1)*(A.val-B).rank +
      Module.finrank ℂ (Module.End.eigenspace (A.inv*B).mulVecLin (1-Fintype.card J)) := by
  have hv := ha.inv.multiply_avoids hb
  obtain ⟨X,Y,he⟩ := QGCT.TensorPricing.carries_rank (1-A.inv*B)
  have hf := Corners.forced hv he hJ
  have hr : (1-A.inv*B).rank = (A.val-B).rank := by
    have h : IsUnit A.inv.det := (Matrix.isUnit_iff_isUnit_det A.inv).mp (A⁻¹).isUnit
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det A.inv (A.val-B) h,mul_sub,A.inv_val]
  rw [Fintype.card_fin,hr] at hf
  rw [Nat.sub_mul,one_mul]
  omega


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
