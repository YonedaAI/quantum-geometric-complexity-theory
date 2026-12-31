module

public import QGCT.Masking.QueryVectorPanelRates

/-!
# Arbitrary reference operators with strictly decreasing label support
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

theorem LabelSupport.indicators (hu : LabelSupport F G V) (q : J → K) :
    V * diagonal (q ∘ F) = diagonal (q ∘ G) * V := by
  ext y x
  rw [mul_diagonal,diagonal_mul]
  by_cases h : V y x = 0
  · simp [h]
  simp [hu y x h,mul_comm]

theorem LabelSupport.inv (hu : LabelSupport F G U.val) :
    LabelSupport G F U.inv := by
  intro y x hx
  let q := fun t : J => if G x = t then (1:K) else 0
  have hh : U.inv * diagonal (q ∘ G) = diagonal (q ∘ F) * U.inv := by
    calc
      _ = U.inv * (diagonal (q ∘ G) * U.val) * U.inv := by
        rw [mul_assoc,mul_assoc,U.val_inv,mul_one]
      _ = _ := by rw [← hu.indicators,← mul_assoc,U.inv_val,one_mul]
  have he := congrArg (fun A => A y x) hh
  rw [mul_diagonal,diagonal_mul,mul_comm (U.inv y x)] at he
  have ht := mul_right_cancel₀ hx he
  by_contra hn
  simp [q,hn] at ht

/-- No invertibility or support restrictions are imposed on the reference
matrix outside S. The exact transport may be any invertible matching matrix. -/
theorem LabelSupport.below {L : Type*} [LinearOrder L]
    (hu : LabelSupport F G U.val) (w : J → L) (S : Finset I)
    (hv : ∀ x ∈ S, ∀ y, V y x ≠ 0 → w (G y) < w (F x)) :
    #S ≤ (U.val-V).rank := by
  let e := fun x : S => x.val
  let D := (U.inv * V).submatrix e e
  have hd (y x : S) (h : D y x ≠ 0) : w (F (e y)) < w (F (e x)) := by
    change (U.inv * V) (e y) (e x) ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [← hu.inv (e y) z (left_ne_zero_of_mul hz)]
    exact hv (e x) x.property z (right_ne_zero_of_mul hz)
  have he : -U.inv * (U.val-V) = U.inv * V - 1 := by
    rw [neg_mul,mul_sub,neg_sub,U.inv_val]
  have hr := (Matrix.rank_mul_le_right (-U.inv) (U.val-V))
  rw [he] at hr
  have hh := ((U.inv*V-1).rank_submatrix_le_of_finite_width e e).trans hr
  rw [Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,Matrix.submatrix_one e (Subtype.val_injective),
    strict_rank (w ∘ F ∘ e) D hd,Fintype.card_coe] at hh
  exact hh


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
