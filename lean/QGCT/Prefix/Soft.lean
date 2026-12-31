module

public import QGCT.Prefix.Staircase

/-!
# Vanishing margins erase the cost even for tables with many thresholds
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

open Matrix TensorPricing

def soft : Matrix (Fin (c+1)) (Fin (m+1)) ℝ :=
  .of fun i j => slope (seen D c m).card (rowNumber D c m i.val) (columnNumber D c m j)

theorem soft_mem (i : Fin (c+1)) (j : Fin (m+1)) :
    soft D c m i j ∈ Set.Icc (0:ℝ) 1 :=
  (slope_bounds (rowNumber_le D c m i.val) (columnNumber_bounds D c m j).1
    (columnNumber_bounds D c m j).2).1

theorem soft_accurate :
    Accurate (margin (seen D c m).card) (grid D c m ℝ) (soft D c m) := by
  intro i j
  rw [entry]
  have h := (slope_bounds (rowNumber_le D c m i.val) (columnNumber_bounds D c m j).1
    (columnNumber_bounds D c m j).2).2
  simpa only [columnNumber_iff,soft,of_apply] using h

theorem soft_rank : (soft D c m).rank ≤ 2 := by
  let s : ℝ := (seen D c m).card
  let X : Matrix (Fin (c+1)) Bool ℝ :=
    .of fun i u => if u then (s+1+rowNumber D c m i.val)/(2*s+1) else 1
  let Y : Matrix Bool (Fin (m+1)) ℝ := .of fun u j =>
    if u then 1 else -(columnNumber D c m j:ℝ)/(2*s+1)
  have h : soft D c m = X * Y := by
    ext i j
    simp [soft,slope,X,Y,Matrix.mul_apply,s]
    ring
  rw [h]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width X)

theorem soft_price {E : Type*} [PseudoMetricSpace E] (x y : E) :
    ∃ r ∈ networkPrices x y (soft D c m), r ≤ dist x y := by
  refine ⟨_,(optimal_networkPrice x y (soft D c m)).1,?_⟩
  unfold twoSitePrice
  have hb : bits (soft D c m).rank ≤ 1 := by
    rcases Nat.eq_zero_or_pos (soft D c m).rank with h|h
    · simp [h,bits]
    refine (bits_mono h (soft_rank D c m)).trans ?_
    have hp : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    simp [bits,div_self hp]
  simpa using mul_le_mul_of_nonneg_left hb (dist_nonneg (x:=x) (y:=y))

theorem cheap_margin {E : Type*} [PseudoMetricSpace E] (x y : E) :
    ∃ ε : ℝ, ε < 1/2 ∧ ∃ A : Matrix (Fin (c+1)) (Fin (m+1)) ℝ,
      (∀ i j, A i j ∈ Set.Icc (0:ℝ) 1) ∧ Accurate ε (grid D c m ℝ) A ∧
      A.rank ≤ 2 ∧ ∃ r ∈ networkPrices x y A, r ≤ dist x y :=
  ⟨_,margin_lt _,_,soft_mem D c m,soft_accurate D c m,soft_rank D c m,soft_price D c m x y⟩
end QGCT.Prefix
