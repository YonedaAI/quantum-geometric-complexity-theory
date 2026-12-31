module

public import QGCT.Return.Slice

/-!
# A full-turn fixed vector can be split and reassembled without division
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
open scoped Fin.CommRing
variable {I K X α : Type*} [Fintype I] [DecidableEq I] [Field K]
    {L : ℕ} [NeZero L] {t : I → Fin L} {A : Matrix I I K}

def combine (t : I → Fin L) (y : Fin L → Times A) (i : I) : K := (y (t i)).val i

theorem travel (hg : Graded t A) (y : Fin L → Times A) (i : I) (j : ℕ) :
    (A^j *ᵥ combine t y) i = (y (t i + (j : Fin L))).val i := by
  nth_rw 1 [← iterate_fixed (y (t i + (j : Fin L))).property j]
  simp only [Matrix.mulVec,dotProduct,combine]
  apply sum_congr rfl
  intro k _
  by_cases h : (A^j) i k = 0
  · simp [h]
  rw [lifted hg j i k h]

theorem combine_fixed (hg : Graded t A) (y : Fin L → Times A) :
    combine t y ∈ Times (A^L) := by
  rw [times_iff]
  ext i
  rw [travel hg,Fin.natCast_eq_zero.mpr (dvd_refl _),add_zero]
  rfl

theorem read_at (hg : Graded t A) (a : Fin L) (x : I → K) (i : I) :
    spreadAt t A a x i = (A^(a-t i).val *ᵥ x) i := by
  rw [spreadAt,Matrix.sum_mulVec,Finset.sum_apply,
    Finset.sum_eq_single_of_mem (a-t i).val (mem_range.mpr (Fin.isLt _))]
  · have hc : ((a-t i).val : Fin L) = a-t i := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)]
    rw [sliced hg,hc,add_sub_cancel,ite_eq_left rfl]
  intro j hj hn
  rw [sliced hg]
  apply ite_eq_right
  intro he
  have hv : a-t i = (j:Fin L) := by rw [he,add_sub_cancel_left]
  rw [hv,Fin.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)] at hn
  exact hn rfl

theorem read_zero (hg : Graded t A) (x : I → K) (i : I) :
    spreadAt t A (t i) x i = x i := by
  rw [read_at hg,sub_self,Fin.val_zero,pow_zero,one_mulVec]

theorem read_combined (hg : Graded t A) (y : Fin L → Times A) (a : Fin L) :
    spreadAt t A a (combine t y) = (y a).val := by
  funext i
  have hc : ((a-t i).val : Fin L) = a-t i := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)]
  rw [read_at hg,travel hg,hc,add_sub_cancel]
end QGCT.Return
