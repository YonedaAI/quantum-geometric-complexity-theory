module

public import QGCT.Masking.QueryVectorFrobeniusRank

/-!
# Every intertwiner stays far in rank from the full centralizer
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

open Matrix
variable {K I J W : Type*} [Field K] [Fintype I] [Fintype J] [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
theorem operator_sub_rank (A B : Matrix W W K) : (A-B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,by
    rw [map_neg,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.sub_mulVec,sub_eq_add_neg]⟩

theorem movement (A C : Matrix W W K) (U : GL W K) (hc : A*C = C*A) :
    (A-U.val*A*(U⁻¹).val).rank ≤ 2*(U.val-C).rank := by
  have he : A-U.val*A*(U⁻¹).val =
      (A*(U.val-C)-(U.val-C)*A)*(U⁻¹).val := by
    rw [mul_sub,sub_mul U.val C A,hc,sub_sub_sub_cancel_right,sub_mul,mul_assoc A U.val,Units.mul_inv,mul_one]
  rw [he,two_mul]
  exact (rank_mul_le_left _ _).trans ((operator_sub_rank _ _).trans
    (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _)))

theorem movement_error (A B C : Matrix W W K) (U : GL W K) (hc : A*C=C*A) :
    (A-B).rank ≤ 2*(U.val-C).rank + (U.val*A*(U⁻¹).val-B).rank := by
  have ht := operator_sub_rank (A-U.val*A*(U⁻¹).val) (B-U.val*A*(U⁻¹).val)
  rw [sub_sub_sub_cancel_right] at ht
  have hn : (B-U.val*A*(U⁻¹).val).rank = (U.val*A*(U⁻¹).val-B).rank := by
    rw [← neg_sub,← neg_one_smul K,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by simp))]
  rw [hn] at ht
  exact ht.trans (Nat.add_le_add_right (movement A C U hc) _)

theorem conjugate_combination {P R : I → Matrix W W ℂ} (U : GL W ℂ)
    (h : ∀ i, U.val*P i*(U⁻¹).val = R i) (u : I → ℂ) :
    U.val*combination P u*(U⁻¹).val = combination R u := by
  simp only [combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,h]

theorem OperatorDistance.centralizer {P R : I → Matrix W W ℂ} {Q : J → Matrix W W ℂ}
    {r : ℕ} (h : OperatorDistance r (fun i => P i - R i) Q)
    (u : I → ℂ) (hu : u ≠ 0) (v : J → ℂ) (U : GL W ℂ) (C : Matrix W W ℂ)
    (hc : combination P u*C=C*combination P u) :
    r < 2*(U.val-C).rank +
      (U.val*combination P u*(U⁻¹).val-(combination R u + combination Q v)).rank := by
  have ht := h u hu v
  rw [combination_sub,sub_sub] at ht
  exact ht.trans_le (movement_error _ _ _ _ hc)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
