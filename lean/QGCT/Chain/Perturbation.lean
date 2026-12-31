module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Relative weighted errors preserve independence of disjoint signals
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

/-- Weighted absolute deviation from zero. Zero weights are allowed. -/
def cost (w a : J → ℝ) := ∑ j, w j * |a j|

variable {K : Type*} [Fintype K]

theorem disjoint_sum (v : K → ℝ) (h : ∀ i j, i ≠ j → v i = 0 ∨ v j = 0) :
    |∑ i, v i| = ∑ i, |v i| := by
  by_cases hz : ∀ i, v i = 0
  · simp [hz]
  obtain ⟨i,hi⟩ := not_forall.mp hz
  have h0 (j : K) (hj : j ≠ i) : v j = 0 := (h j i hj).resolve_right hi
  rw [Fintype.sum_eq_single i h0,Fintype.sum_eq_single i (fun j hj => by simp [h0 j hj])]

theorem cost_exact (w : J → ℝ) (v : K → J → ℝ) (a : K → ℝ)
    (hs : ∀ i j, i ≠ j → ∀ b, v i b = 0 ∨ v j b = 0) :
    cost w (∑ i, a i • v i) = ∑ i, |a i| * cost w (v i) := by
  unfold cost
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm (s:=univ (α:=K))]
  refine sum_congr rfl fun j _ => ?_
  rw [disjoint_sum (fun i => a i * v i j) (by
    intro i k h
    rcases hs i k h j with hi|hk
    · exact Or.inl (by simp [hi])
    · exact Or.inr (by simp [hk])),Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [abs_mul]; ring

theorem cost_le (hw : ∀ j, 0 ≤ w j) (v : K → J → ℝ) (a : K → ℝ) :
    cost w (∑ i, a i • v i) ≤ ∑ i, |a i| * cost w (v i) := by
  unfold cost
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm (s:=univ (α:=K))]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw j)).trans_eq ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [abs_mul]; ring

theorem independence (hw : ∀ j, 0 ≤ w j) (v u : K → J → ℝ)
    (hs : ∀ i j, i ≠ j → ∀ b, v i b = 0 ∨ v j b = 0)
    (hc : ∀ i, cost w (v i-u i) < cost w (v i)) :
    LinearIndependent ℝ u := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra hi
  have ht := cost_le hw (fun j => v j - u j) a
  simp only [smul_sub,sum_sub_distrib,ha,sub_zero] at ht
  rw [cost_exact w v a hs] at ht
  exact ht.not_gt (sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (hc j).le (abs_nonneg _))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hc i) (abs_pos.mpr hi)⟩)
end QGCT.Chain
