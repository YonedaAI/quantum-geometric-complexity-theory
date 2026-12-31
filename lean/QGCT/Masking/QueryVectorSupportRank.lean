module

public import QGCT.Masking.QueryVectorLabelSupport

/-!
# Distance from a permutation to a matrix with prescribed label support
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

/-- A strictly label-increasing entry condition gives an invertible
difference from the identity, without choosing an ordering on rows. -/
theorem strict_rank [LinearOrder J] (w : I → J) (D : Matrix I I K)
    (hd : ∀ y x, D y x ≠ 0 → w y < w x) : (D-1).rank = Fintype.card I := by
  have he : Function.Injective (D-1).mulVec := by
    intro u v huv
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i,hi,hm⟩ := exists_max_image (univ.filter fun i => u i ≠ v i) w
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have h : (D *ᵥ u) i = (D *ᵥ v) i := by
      unfold Matrix.mulVec dotProduct
      apply sum_congr rfl
      intro t _
      by_cases hz : D i t = 0
      · simp [hz]
      have ht : u t = v t := of_not_not fun hx =>
        (hd i t hz).not_ge (hm t (mem_filter.mpr ⟨mem_univ _,hx⟩))
      rw [ht]
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec] at huv
    have hh := congrFun huv i
    rw [Pi.sub_apply,Pi.sub_apply,h] at hh
    exact (mem_filter.mp hi).2 (sub_right_injective hh)
  obtain ⟨A,hA⟩ := Matrix.mulVec_injective_iff_isUnit.mp he
  rw [← hA,Matrix.rank_unit]

theorem LabelSupport.order_bound [LinearOrder J] {F G : I → J} {U : Matrix I I K}
    (hu : LabelSupport F G U) (ρ : Equiv.Perm I) :
    #{x | F x < G (ρ x)} ≤ (U - basisMap K ρ).rank := by
  let S := univ.filter fun x => F x < G (ρ x)
  let e := fun x : S => x.val
  let D := U.submatrix (ρ ∘ e) e
  have hh (y x : S) (hy : D y x ≠ 0) : F (e y) < F (e x) := by
    rw [hu (ρ (e y)) (e x) hy]
    exact (mem_filter.mp y.property).2
  have he : (basisMap K ρ).submatrix (ρ ∘ e) e = 1 := by
    ext y x
    simp [e,Matrix.one_apply]
  have hr := (U - basisMap K ρ).rank_submatrix_le_of_finite_width (ρ ∘ e) e
  rw [Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,he,strict_rank (F ∘ e) _ hh,Fintype.card_coe] at hr
  exact hr

/-- At least half the disagreeing positions survive in the rank, for
arbitrary label spaces and matrices. -/
theorem LabelSupport.distance [Fintype J] {F G : I → J} {U : Matrix I I K}
    (hu : LabelSupport F G U) (ρ : Equiv.Perm I) :
    #{x | F x ≠ G (ρ x)} ≤ 2*(U - basisMap K ρ).rank := by
  let e := Fintype.equivFin J
  have ho : LabelSupport (e ∘ F) (e ∘ G) U := fun y x h => congrArg e (hu y x h)
  have hr : LabelSupport (OrderDual.toDual ∘ e ∘ F) (OrderDual.toDual ∘ e ∘ G) U :=
    fun y x h => congrArg (OrderDual.toDual ∘ e) (hu y x h)
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add (ho.order_bound ρ) (hr.order_bound ρ))
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x hx
  rcases lt_or_gt_of_ne (e.injective.ne (mem_filter.mp hx).2) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
