module

public import QGCT.Contrast.Resolution
public import QGCT.TensorPricing.TriangleRank

/-!
# The unique worst law has full rank except for one direction in even size
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Matrix
variable {n : ℕ} [NeZero n]

theorem rank_plus {I J : Type*} [Fintype J] (A B : Matrix I J ℝ) :
    (A+B).rank ≤ A.rank + B.rank := by
  simp only [←Matrix.finrank_range_mulVecLin]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp only [mulVecLin_apply,add_mulVec]⟩

theorem checker_rank (n : ℕ) [NeZero n] : (checker n).rank = 1 := by
  have hh : checker n ≠ 0 := by
    intro h
    have he := congrArg (fun A : Board n => A 0 0) h
    simp [checker,vecMulVec,alt] at he
  exact le_antisymm (rank_vecMulVec_le ..) (TensorPricing.Triangle.rank_pos_of_ne_zero _ hh)

theorem defect_rank (n : ℕ) [NeZero n] : (defect n).rank = if n%2 = 0 then 1 else 0 := by
  rw [defect]
  split
  · exact checker_rank n
  exact rank_zero

theorem saturation (n : ℕ) [NeZero n] : (magnitude n).rank + (defect n).rank = n := by
  have hu := rank_add_rank_le_card_of_mul_eq_zero (annihilate n)
  rw [rank_transpose,Fintype.card_fin] at hu
  have hl := (rank_plus ((magnitude n).transpose * recover n) (defect n)).trans
    (Nat.add_le_add_right (rank_mul_le_left _ _) _)
  rw [resolution,rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (size_pos n).ne'),rank_one, Fintype.card_fin,rank_transpose] at hl
  exact le_antisymm hu hl

theorem joint_rank (n : ℕ) [NeZero n] :
    (joint n).rank = if n%2 = 0 then n-1 else n := by
  have he : joint n = ((n:ℝ)*width n)⁻¹ • magnitude n := by
    ext i j
    simp only [joint,Matrix.of_apply,magnitude,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (mul_pos (size_pos n) (width_pos n)).ne'))]
  have hs := saturation n
  rw [defect_rank] at hs
  split_ifs at * <;> omega

theorem extremal_rank {w : Board n} {t : ℝ} (hw : Law w) (he : Extremal w t)
    (h0 : 0 < t) (h1 : t < 1) :
    w.rank = if n%2 = 0 then n-1 else n := by
  rw [(unique hw h0 h1).mp he,joint_rank]
end QGCT.Contrast
