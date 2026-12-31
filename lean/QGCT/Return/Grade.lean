module

public import QGCT.Cycles.RoutePrice

/-!
# Traces vanish away from the returns to the initial layer
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {K : Type*} [Field K] {A : Matrix I I K} {n : ℕ}

open scoped Fin.CommRing
variable {L : ℕ} [NeZero L]

def Graded (t : I → Fin L) (A : Matrix I I K) :=
  ∀ i j, A i j ≠ 0 → t j = t i + 1

theorem lifted {t : I → Fin L} (hg : Graded t A) (j : ℕ) (x y : I)
    (h : (A^j) x y ≠ 0) : t y = t x + (j : Fin L) := by
  induction j generalizing y with
  | zero =>
    have he : x=y := by
      by_contra hn
      simp [hn] at h
    simp [he]
  | succ j ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [hg z y (right_ne_zero_of_mul hz),ih z (left_ne_zero_of_mul hz),
      Nat.cast_succ,add_assoc]

theorem vanishes {t : I → Fin L} (hg : Graded t A) (hj : ¬ L ∣ n) : (A^n).trace = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra h
  have he := lifted hg n i i h
  exact hj (Fin.natCast_eq_zero.mp (add_left_cancel (he.symm.trans (add_zero (t i)).symm)))

variable {D : Network α X} {π : Equiv.Perm X} {S : Set α}

theorem cylinder_grade {A : Matrix (Row D) (Row D) K}
    (h : LabelSupport ((labels D π).source S) ((labels D π).target S) A) :
    Graded Prod.fst A := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hx
  have hh : j = finRotate _ i := congrArg (fun z => z.1.1) (h _ _ hx)
  exact hh.trans (finRotate_apply _)
end QGCT.Return
