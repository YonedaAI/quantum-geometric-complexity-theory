module

public import QGCT.Tomography.Ranks

/-!
# How many measurements identify a finite system?
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {A : Experiment E} {x : I → E} {L M N : ℕ}

theorem Determines.mono (h : Determines A x M) (hN : M ≤ N) : Determines A x N :=
  fun B he => h B (he.cut hN)

variable [Fintype I]

theorem growth_before (h : ¬Determines A x (2*L+1)) :
    finrank ℂ (ball A x 0) + L + 1 ≤ finrank ℂ (ball A x (L+1)) := by
  have hg := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (monotone_ball A x L) (fun he => h (odd_unique.mpr he.symm)))
  induction L with
  | zero => exact hg
  | succ L ih =>
    have hp : ¬Determines A x (2*L+1) := fun he => h (he.mono (by omega))
    have hh := ih hp (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (monotone_ball A x L) (fun he => hp (odd_unique.mpr he.symm))))
    omega

theorem identifies (h : finrank ℂ (ball A x (L+1)) ≤ finrank ℂ (ball A x 0) + L) :
    Determines A x (2*L+1) := by
  by_contra hh
  exact Nat.not_succ_le_self _ ((growth_before hh).trans h)

theorem horizon [FiniteDimensional ℂ E] (A : Experiment E) (x : I → E) :
    Determines A x (2*(finrank ℂ E - finrank ℂ (ball A x 0))+1) := by
  apply identifies
  exact (Submodule.finrank_le _).trans (by omega)

theorem horizon_all [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {B : Experiment F} {y : I → F}
    (h : Fits (table A x) (2*(finrank ℂ E - finrank ℂ (ball A x 0))+1) B y) :
    table A x = table B y :=
  (odd_unique.mp (horizon A x)).forces h

theorem unbounded_iff : (∀ N, ¬Determines A x N) ↔
    ∀ d : ℕ, ∃ L, d < finrank ℂ (ball A x L) := by
  constructor
  · intro h d
    exact ⟨d+1,lt_of_lt_of_le (by omega) (growth_before (L := d) (h _))⟩
  intro h N he
  have heq (l : ℕ) : ball A x (N+l) = ball A x N := by
    induction l with
    | zero => rfl
    | succ l ih => exact (show ball A x (N+l+1) = _ from
        odd_unique.mp (he.mono (show N ≤ 2*(N+l)+1 by omega))).trans ih
  obtain ⟨L,hL⟩ := h (finrank ℂ (ball A x N))
  have hh : ball A x L ≤ ball A x (N+L) := by
    rw [Nat.add_comm]
    exact monotone_nat_of_le_succ (f := ball A x) (monotone_ball A x) (Nat.le_add_right ..)
  rw [heq L] at hh
  exact hL.not_ge (Submodule.finrank_mono hh)

end QGCT.Tomography
