module

public import QGCT.Chain.Perturbation
public import Mathlib.Data.Finset.Max

/-!
# Weighted distances for nested binary rows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

structure Nested (U : Matrix I J ℝ) : Prop where
  bits : ∀ i j, U i j = 0 ∨ U i j = 1
  ordered : ∀ {a b : I}, a ≤ b → ∀ j, U a j ≤ U b j

def mass (w : J → ℝ) (U : Matrix I J ℝ) (i : I) := ∑ j, w j * U i j

def Close (w : J → ℝ) (ε : ℝ) (U A : Matrix I J ℝ) :=
  ∀ i, cost w (U.row i - A.row i) ≤ ε

def Pack (w : J → ℝ) (ε : ℝ) (U : Matrix I J ℝ) (s : Finset I) :=
  (∀ i ∈ s, ε < mass w U i) ∧
    ∀ i ∈ s, ∀ j ∈ s, i < j → mass w U i + 2*ε < mass w U j

theorem mass_mono (h : Nested U) (hw : ∀ j, 0 ≤ w j) : Monotone (mass w U) :=
  fun _ _ hab => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.ordered hab j) (hw j)

theorem row_cost (h : Nested U) (w : J → ℝ) (i : I) : cost w (U.row i) = mass w U i := by
  refine sum_congr rfl fun j _ => ?_
  change w j * |U i j| = _
  rcases h.bits i j with he|he <;> simp [he]

theorem distance (h : Nested U) (w : J → ℝ) {a b : I} (hab : a ≤ b) :
    cost w (U.row b-U.row a) = mass w U b - mass w U a := by
  unfold mass
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  change w j * |U b j - U a j| = _
  rw [abs_of_nonneg (sub_nonneg.mpr (h.ordered hab j)),mul_sub]

omit [LinearOrder I] in
theorem step_error (hw : ∀ j, 0 ≤ w j) (hc : Close w ε U A) (a b : I) :
    cost w (U.row b - U.row a - (A.row b - A.row a)) ≤ 2*ε := by
  refine le_trans ?_ (show cost w (U.row b-A.row b) + cost w (U.row a-A.row a) ≤ 2*ε by
    linarith only [hc b,hc a])
  unfold cost
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw j)
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

def middle (U : Matrix I J ℝ) (a b : I) (j : J) := (U a j + U b j)/2

theorem middle_cost (h : Nested U) (hw : ∀ j, 0 ≤ w j) {a i b : I} (ha : a ≤ i)
    (hb : i ≤ b) :
    cost w (U.row i - middle U a b) ≤ (mass w U b - mass w U a)/2 := by
  rw [← distance h w (ha.trans hb),cost,cost,Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw j)
  change |U i j - (U a j + U b j)/2| ≤ |U b j-U a j|/2
  rw [abs_of_nonneg (sub_nonneg.mpr (h.ordered (ha.trans hb) j)),abs_le]
  constructor <;> linarith only [h.ordered ha j,h.ordered hb j]
end QGCT.Chain
