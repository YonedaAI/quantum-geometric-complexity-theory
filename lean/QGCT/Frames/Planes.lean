module

public import QGCT.Frames.Modes

/-!
# Full planes and orthogonal sums of direction systems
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

variable {μ κ ν : Type} [Fintype κ]

def Directions.join (P : Directions ι μ) (Q : Directions κ ν) : Directions (ι ⊕ κ) (μ ⊕ ν) where
  slot := Sum.map P.slot Q.slot
  vec := Sum.elim P.vec Q.vec
  isometry i j h := by
    cases i <;> cases j <;> simp only [Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · exact P.isometry _ _ h
    exact Q.isometry _ _ h
  primal b := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, P.primal, Q.primal,
      Fintype.card_sum, Nat.cast_add]
  dual b := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, P.dual, Q.dual,
      Fintype.card_sum, Nat.cast_add]

def axis (a b : Bool) : ℝ := if a = b then 1 else 0

theorem axis_dot (a b : Bool) : (∑ j, axis a j * axis b j) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool, axis]

theorem axis_norm (b : Bool) : (∑ a, 2 * (axis a b)^2) = 2 := by
  cases b <;> norm_num [Fintype.sum_bool, axis]

theorem change_norm (b : Bool) : (∑ a, (rotate (axis a) b)^2) = 2 := by
  cases b <;> norm_num [Fintype.sum_bool, rotate_apply, axis]

def planes (m : ℕ) : Directions (Fin m × Bool) (Fin m) where
  slot := Prod.fst
  vec i := axis i.2
  isometry i j h := by
    obtain ⟨a,s⟩ := i
    obtain ⟨b,t⟩ := j
    change a = b at h
    subst b
    simpa using axis_dot s t
  primal b := by
    rw [Fintype.sum_prod_type]
    simp only [axis_norm]
    simp
  dual b := by
    rw [Fintype.sum_prod_type]
    simp only [change_norm]
    simp
end QGCT.Frames
