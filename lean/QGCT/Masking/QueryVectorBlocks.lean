module

public import QGCT.Masking.QueryVectorRecodings

/-!
# Sharp rank increments for two overlapping blocks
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

variable {K I J L M : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    {r : ℕ} {A : Matrix I J K} {B : Matrix I L K} {C : Matrix I M K}

/-- All field-linear combinations with even one nonzero coefficient
on the new block stay far from the auxiliary span. -/
theorem DistanceMod.block (h : DistanceMod r A (B.fromCols C)) (u : J → K)
    (hu : u≠0) (v : L → K) (w : M → K) :
    r < #{x | A.mulVec u x ≠ B.mulVec v x + C.mulVec w x} := by
  have ht := h u hu (Sum.elim v w)
  rw [Matrix.fromCols_mulVec] at ht
  exact ht

theorem DistanceMod.drop (h : DistanceMod r A (B.fromCols C)) : DistanceMod r A C := by
  intro u hu w
  simpa using h.block u hu 0 w

theorem DistanceMod.join (h : DistanceMod r A (B.fromCols C)) (hb : DistanceMod r B C) :
    DistanceMod r (A.fromCols B) C := by
  intro z hz w
  rw [Matrix.fromCols_mulVec]
  by_cases hu : z ∘ Sum.inl = 0
  · have hv : z ∘ Sum.inr ≠ 0 := by
      intro hv
      apply hz
      funext i
      cases i with
      | inl i => exact congrFun hu i
      | inr i => exact congrFun hv i
    rw [hu,Matrix.mulVec_zero,zero_add]
    exact hb _ hv _
  have hh := h.block _ hu (-(z ∘ Sum.inr)) w
  rw [Matrix.mulVec_neg] at hh
  apply hh.trans_le
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 ?_⟩
  rw [Pi.neg_apply]
  exact eq_neg_add_of_add_eq (by rwa [add_comm])

theorem DistanceMod.difference {B : Matrix I J K} (h : DistanceMod r A (B.fromCols C)) :
    DistanceMod r (A-B) C := by
  intro u hu w
  rw [Matrix.sub_mulVec]
  simpa only [Pi.sub_apply,ne_eq,sub_eq_iff_eq_add',add_comm] using h.block _ hu u w

theorem DistanceMod.reverse {B : Matrix I J K} (h : DistanceMod r (A-B) C) :
    DistanceMod r (B-A) C := by
  intro u hu w
  have ht := h (-u) (neg_ne_zero.mpr hu) w
  rwa [Matrix.mulVec_neg, ← Matrix.neg_mulVec,neg_sub] at ht

theorem DistanceMod.swap (h : DistanceMod r (A.fromCols B) C) :
    DistanceMod r (B.fromCols A) C := by
  intro u hu w
  let v : J ⊕ L → K := Sum.elim (u ∘ Sum.inr) (u ∘ Sum.inl)
  have hv : v ≠ 0 := by
    intro e
    apply hu
    funext i
    cases i with
    | inl i => exact congrFun e (Sum.inr i)
    | inr i => exact congrFun e (Sum.inl i)
  have hh := h v hv w
  rw [Matrix.fromCols_mulVec,add_comm] at hh
  rw [Matrix.fromCols_mulVec]
  exact hh

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
