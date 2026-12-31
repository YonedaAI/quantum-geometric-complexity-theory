module

public import QGCT.Holography.Area
public import QGCT.Langlands.ArithmeticWalsh

/-!
# Resolving the joint spectrum with binary phase operators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

open Langlands.Arithmetic

variable {J : Type*} {F : J → I → Bool} [Fintype E]

def Resolves (V : E → Matrix A I ℂ) (F : J → I → Bool) :=
  ∀ j, Recovers V (Phase.matrix (F j))

def Separates (F : J → I → Bool) := ∀ i k, i ≠ k → ∃ j, F j i ≠ F j k

/-- Joint binary phase recovery distinguishes exactly the labels with
different columns. No single phase has to have simple spectrum. -/
theorem Resolves.off (h : Resolves V F) (e f : E) {i j : I} {u : J}
    (hu : F u i ≠ F u j) : ((V e)ᴴ * V f) i j = 0 := by
  have hh := recovery_iff.mp (h u) e f
  have he := congrArg (fun M : Matrix I I ℂ => M i j) hh
  simp only [Phase.matrix,diagonal_mul,mul_diagonal] at he
  have hne : (if F u j then (-1:ℂ) else 1) ≠ (if F u i then (-1:ℂ) else 1) := by
    cases hx : F u j <;> cases hy : F u i <;> norm_num <;> exact absurd (hy.trans hx.symm) hu
  by_contra hn
  exact hne (mul_left_cancel₀ hn (he.trans (mul_comm _ _)))

theorem Resolves.labels (h : Resolves V F) (hs : Separates F) : Labels V := by
  intro i
  apply recovery_iff.mpr
  intro e f
  have hd : (V e)ᴴ * V f = diagonal (fun j => profile V j e f) := by
    ext j k
    by_cases hj : j = k
    · subst k; rw [diagonal_apply_eq]; rfl
    obtain ⟨u,hu⟩ := hs _ _ hj
    rw [h.off e f hu,diagonal_apply_ne _ hj]
  rw [hd]
  ext j k
  rw [diagonal_mul,mul_diagonal,Matrix.single_apply]
  split
  · next he => rw [←he.1,←he.2,mul_one,one_mul]
  · rw [mul_zero,zero_mul]

theorem Labels.resolves (h : Labels V) (F : J → I → Bool) : Resolves V F := by
  intro j
  apply h.permitted.mpr
  intro i k he
  by_cases hik : i = k
  · rw [hik]
  exact False.elim (he (diagonal_apply_ne _ hik))
end QGCT.Holography
