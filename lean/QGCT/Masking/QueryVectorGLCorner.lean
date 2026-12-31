module

public import QGCT.Masking.QueryVectorGLSpectralCost
public import QGCT.TensorPricing.CopyShared

/-!
# Splitting a correction through the label projections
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

open CyclicProjection
variable [DecidableEq J] {M : Type*} [Fintype M] [DecidableEq M]

def part (F : I → J) (j : J) : Matrix I I ℂ :=
  diagonal fun i => if F i=j then 1 else 0

omit [Fintype I] in
theorem parts [Fintype J] (F : I → J) : ∑ j, part F j = 1 := by
  ext y x
  by_cases h : y=x
  · subst y;simp [Matrix.sum_apply,part]
  simp [Matrix.sum_apply,part,h]

theorem sandwich {A : Matrix I I ℂ} (ha : Avoids F F A) (j : J) :
    part F j * (1-A) * part F j = part F j := by
  ext y x
  rw [part,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,
    Matrix.one_apply,Matrix.diagonal_apply]
  by_cases hy : F y=j
  · by_cases hx : F x=j
    · simp [hy,hx,ha x y (hx.trans hy.symm)]
    by_cases he : y=x
    · exact False.elim (hx (he ▸ hy))
    simp [hx,he]
  simp [hy]

variable [Fintype J] {X : Matrix I M ℂ} {Y : Matrix M I ℂ}

def reflected (F : I → J) (X : Matrix I M ℂ) (Y : Matrix M I ℂ) (j : J) :
    Matrix M M ℂ := 1 - Y * part F j * X

omit [Fintype M] in
theorem total (F : I → J) (X : Matrix I M ℂ) (Y : Matrix M I ℂ) :
    ∑ j, reflected F X Y j = (Fintype.card J:ℂ) • (1:Matrix M M ℂ) - Y * X := by
  unfold reflected
  rw [sum_sub_distrib,sum_const,card_univ,← Matrix.sum_mul,← Matrix.mul_sum,parts,Matrix.mul_one]
  rw [Nat.cast_smul_eq_nsmul]

omit [Fintype J] in
theorem reflected_sq {A : Matrix I I ℂ} (ha : Avoids F F A) (he : 1-A=X*Y) (j : J) :
    reflected F X Y j * reflected F X Y j = reflected F X Y j := by
  have hi : Y * part F j * X * (Y * part F j * X) = Y * part F j * X := by
    calc
      _ = Y * (part F j * (1-A) * part F j) * X := by rw [he];simp [Matrix.mul_assoc]
      _ = _ := by rw [sandwich ha]
  unfold reflected
  rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]

theorem dimension {A : Matrix I I ℂ} (ha : Avoids F F A) (he : 1-A=X*Y) :
    (∑ j, (reflected F X Y j).rank) + Fintype.card I = Fintype.card J * Fintype.card M := by
  have hz : A.trace = 0 := sum_eq_zero fun i _ => ha i i rfl
  apply Nat.cast_injective (R:=ℂ)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,← projected_trace (reflected_sq ha he _)]
  rw [← Matrix.trace_sum,total,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Matrix.trace_mul_comm,← he,Matrix.trace_sub,Matrix.trace_one,hz,sub_zero,
    sub_add_cancel,smul_eq_mul]

end Corners


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
