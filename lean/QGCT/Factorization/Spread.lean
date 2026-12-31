module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Every sufficiently long ordered block contains a separated pair
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Accuracy on the two open triangles. We leave diagonal entries unrestricted. -/
def Ordered (x y : ℕ → H) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j < n →
    |⟪x i,y j⟫| ≤ ε ∧ 1 - ε ≤ ⟪x j,y i⟫

/-- The permissible error fixes the branching number. -/
def radix (m : ℕ) := 2*m+2

theorem contrast (a b c d : H) {δ : ℝ}
    (h₁ : ‖a-b‖^2 < δ) (h₂ : ‖c-d‖^2 < δ) :
    ⟪a,c⟫ - ⟪a,d⟫ - (⟪b,c⟫ - ⟪b,d⟫) < δ := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (a-b) (c-d))
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at h
  nlinarith only [h,h₁,h₂,sq_nonneg (‖a-b‖ - ‖c-d‖)]

variable {x y : ℕ → H} {m : ℕ} {ε δ : ℝ}

theorem spread (hs : Ordered x y (radix m) ε)
    (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε) :
    ∃ i < radix m, ∃ j < radix m, δ ≤ ‖x i-x j‖^2 + ‖y i-y j‖^2 := by
  by_contra! hb
  have hdiff (k : ℕ) (hk : k < m) :
      δ ≤ ⟪x 0,y (2*k+1)⟫ - ⟪x 0,y (2*(k+1)+1)⟫ := by
    have hs₁ := (hs (2*k+1) (2*k+2) (by omega) (by unfold radix; omega)).2
    have hs₂ := (abs_le.mp (hs (2*k+2) (2*(k+1)+1) (by omega)
        (by unfold radix; omega)).1).2
    have h₁ := hb (2*k+2) (by unfold radix; omega) 0 (by unfold radix; omega)
    have h₂ := hb (2*k+1) (by unfold radix; omega) (2*(k+1)+1) (by unfold radix; omega)
    have ht := contrast (x (2*k+2)) (x 0) (y (2*k+1)) (y (2*(k+1)+1))
      (δ:=δ) (by linarith only [h₁,sq_nonneg ‖y (2*k+2)-y 0‖])
      (by linarith only [h₂,sq_nonneg ‖x (2*k+1)-x (2*(k+1)+1)‖])
    linarith only [ht,hs₁,hs₂,hd]
  have span (k : ℕ) (hk : k ≤ m) : k*δ ≤ ⟪x 0,y 1⟫ - ⟪x 0,y (2*k+1)⟫ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), hdiff k hk]
  have upper := (abs_le.mp (hs 0 1 (by omega) (by unfold radix; omega)).1).2
  have lower := (abs_le.mp (hs 0 (2*m+1) (by omega) (by unfold radix; omega)).1).1
  linarith only [upper,lower,span m le_rfl,hm]
end QGCT.Factorization
