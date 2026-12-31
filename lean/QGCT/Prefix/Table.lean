module

public import QGCT.Prefix.Threshold

/-!
# The rank of all prefix return measurements in a finite rectangle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Matrix
variable (K : Type*) [Field K]

/-- Read the same zero/one observations in any field. -/
def grid : Matrix (Fin (c+1)) (Fin (m+1)) K :=
  .of fun i j => if Fits D i.val j.val then 1 else 0

theorem grid_real (i : Fin (c+1)) (j : Fin (m+1)) :
    grid D c m ℝ i j = chance D i.val j.val := by
  simp only [grid,of_apply,chance_eq]

theorem entry (i : Fin (c+1)) (j : Fin (m+1)) :
    grid D c m K i j = if cutoff D j.val ≤ i.val then 1 else 0 := by
  simp only [grid,of_apply,cutoff_le]

theorem upper : (grid D c m K).rank ≤ (seen D c m).card := by
  let X : Matrix (Fin (c+1)) (seen D c m) K :=
    .of fun i t => if t.val ≤ i.val then 1 else 0
  let Y : Matrix (seen D c m) (Fin (m+1)) K :=
    .of fun t j => if t.val = cutoff D j.val then 1 else 0
  have h : grid D c m K = X * Y := by
    ext i j
    rw [entry, Matrix.mul_apply]
    by_cases hj : cutoff D j.val ≤ c
    · let t : seen D c m :=
        ⟨cutoff D j.val,(mem_seen D c m).mpr ⟨⟨j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,hj⟩⟩
      rw [Finset.sum_eq_single t]
      · simp [X,Y,t]
      · intro a _ ha
        have hn : a.val ≠ cutoff D j.val := fun he => ha (Subtype.ext he)
        simp [Y,hn]
      · simp
    · rw [ite_eq_right (fun h => hj (h.trans (Nat.le_of_lt_succ i.isLt)))]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hn : a.val ≠ cutoff D j.val := fun he =>
        hj (he ▸ ((mem_seen D c m).mp a.property).2)
      simp [Y,hn]
  rw [h]
  exact (rank_mul_le_left X Y).trans (by simpa using rank_le_card_width X)

theorem triangular :
    ∃ (r : (seen D c m) → Fin (c+1)) (s : (seen D c m) → Fin (m+1)),
      ∀ i j, grid D c m K (r i) (s j) = if j ≤ i then 1 else 0 := by
  let r : (seen D c m) → Fin (c+1) :=
    fun a => ⟨a.val,Nat.lt_succ_of_le ((mem_seen D c m).mp a.property).2⟩
  have h (a : seen D c m) : ∃ j : Fin (m+1), cutoff D j.val = a.val := by
    obtain ⟨j,hj,he⟩ := ((mem_seen D c m).mp a.property).1
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,he⟩
  choose s hs using h
  refine ⟨r,s,fun i j => ?_⟩
  rw [entry,hs j]
  rfl

theorem grid_rank : (grid D c m K).rank = (seen D c m).card := by
  apply le_antisymm (upper D c m K)
  obtain ⟨r,s,h⟩ := triangular D c m K
  let A := (grid D c m K).submatrix r s
  have hh : A.IsLowerTriangular := by
    intro i j hlt
    exact (h i j).trans (ite_eq_right (not_le_of_gt (show i < j from hlt)))
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, det_of_isLowerTriangular _ hh]
    have hone (i : seen D c m) : A i i = 1 := (h i i).trans (ite_eq_left le_rfl)
    simp only [hone,prod_const_one,isUnit_one]
  have hr := A.rank_of_isUnit hu
  rw [Fintype.card_coe] at hr
  rw [← hr]
  exact rank_submatrix_le_of_finite_width _ r s

open Filter

theorem rank_limit :
    Tendsto (fun i => (grid D i i K).rank) atTop atTop ↔ D.language ∉ P encBits := by
  simp only [grid_rank,unbounded_counts]

theorem sat_rank : YonedaAI.UniformGoal ↔
    Tendsto (fun i => (grid sat i i K).rank) atTop atTop := by
  rw [uniform_sat,rank_limit]
end QGCT.Prefix
