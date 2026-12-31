module

public import QGCT.Masking.QueryVectorGLCover

/-!
# Rank charged by support directions in arbitrary additive operator decompositions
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

variable {L : Type*}

omit [DecidableEq I] in
theorem operator_add_rank (A B : Matrix I I K) :
    (A+B).rank ≤ A.rank + B.rank := by
  have hh := operator_sub_rank A (-B)
  rwa [sub_neg_eq_add,← neg_one_smul K,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by simp))] at hh

omit [DecidableEq I] in
theorem operator_sum_rank (A : L → Matrix I I K) (S : Finset L) :
    (∑ i ∈ S, A i).rank ≤ ∑ i ∈ S, (A i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (operator_add_rank ..).trans (Nat.add_le_add_left ih _)

variable [Fintype L]

/-- Delete all summands that move strictly down in label order.
The remaining summands pay the entire dimension, less the rank error. -/
theorem LabelSupport.charge {W : Type*} [LinearOrder W]
    (hu : LabelSupport F G U.val) (w : J → W) (S : Finset L)
    (A : L → Matrix I I K) (c : L → ℕ) (hc : ∀ i, (A i).rank ≤ c i)
    (hv : ∀ i ∈ S, ∀ x y, A i y x ≠ 0 → w (G y) < w (F x)) :
    Fintype.card I + ∑ i ∈ S, c i ≤ (U.val - ∑ i, A i).rank + ∑ i, c i := by
  have hh : Fintype.card I ≤ (U.val - ∑ i∈S, A i).rank := by
    rw [← card_univ]
    apply hu.below w
    intro x _ y hy
    rw [Matrix.sum_apply] at hy
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hy
    exact hv i hi x y he
  have he : U.val - ∑ i∈S, A i = (U.val - ∑ i, A i) + ∑ i∈Sᶜ, A i := by
    rw [← sum_add_sum_compl S A]
    abel
  rw [he] at hh
  have hr := (operator_sum_rank A Sᶜ).trans (sum_le_sum (fun i _ => hc i))
  have ht := (hh.trans (operator_add_rank ..)).trans (Nat.add_le_add_left hr _)
  rw [← sum_add_sum_compl S c]
  omega


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
