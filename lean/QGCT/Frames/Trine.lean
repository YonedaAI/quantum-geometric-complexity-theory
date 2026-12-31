module

public import QGCT.Frames.Modes
public import Mathlib.Tactic.FinCases

/-!
# Three equal projective directions in a real plane
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

/-- Three unit vectors at angles 0, 120 and 240 degrees. -/
def tri (i : Fin 3) (b : Bool) : ℝ :=
  if i = 0 then (if b then 0 else 1)
  else if b then (if i = 1 then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2)
  else -1 / 2

theorem tri_norm (i : Fin 3) : (∑ b, tri i b * tri i b) = 1 := by
  fin_cases i <;> norm_num [tri, Fintype.sum_bool] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem tri_coord (b : Bool) : (∑ i, 2 * (tri i b)^2) = 3 := by
  cases b <;> norm_num [Fin.sum_univ_three, tri]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem tri_rotated (b : Bool) : (∑ i, (rotate (tri i) b)^2) = 3 := by
  cases b <;> norm_num [Fin.sum_univ_three, rotate_apply, tri] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def triangle : Directions (Fin 3) (Fin 3) where
  slot := id
  vec := tri
  isometry i j h := by
    change i = j at h
    subst j
    simp only [tri_norm, ite_true]
  primal b := by simpa using tri_coord b
  dual b := by simpa using tri_rotated b
end QGCT.Frames
