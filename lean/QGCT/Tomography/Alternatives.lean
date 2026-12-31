module

public import QGCT.Tomography.Grading

/-!
# Maximal growth or permanent saturation for a graded probe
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

variable {A : Experiment E} {x : Unit → E}

theorem Graded.even_boundary (h : Graded (table A x)) (L : ℕ) :
    Determines A x (2*L) ↔ Even (finrank ℂ (ball A x L)) := by
  constructor
  · intro he
    exact (h.flat L).mp (he.mono (by omega))
  intro he
  rw [Nat.even_iff] at he
  cases L with
  | zero =>
    apply initial.mpr
    intro i
    by_contra hn
    have hp := initial_positive A x i hn
    have hl := ball_bound A x 0
    rw [Fintype.card_unit] at hl
    omega
  | succ L =>
    apply even_unique.mpr
    intro b
    have h₁ := h.balanced L b
    have h₂ := next_bound A x L b
    have h₃ := Submodule.finrank_mono (branch_le A x L b)
    rw [Nat.even_iff] at h₁
    rw [Fintype.card_unit] at h₂
    exact Submodule.eq_of_le_of_finrank_eq (branch_le ..) (by omega)

theorem Graded.grows (h : Graded (table A x)) (L : ℕ) (he : ¬Determines A x (2*L)) :
    finrank ℂ (ball A x L) = 2*L+1 := by
  have step (j : ℕ) (h' : ¬Determines A x (2*j)) :
      finrank ℂ (ball A x j) % 2 = 1 := by
    rw [h.even_boundary,Nat.even_iff] at h'
    omega
  induction L with
  | zero =>
    have hh := step 0 he
    have hb := ball_bound A x 0
    rw [Fintype.card_unit] at hb
    omega
  | succ L ih =>
    have hn : ¬Determines A x (2*L) := fun hd => he (hd.mono (by omega))
    have hp := ih hn
    have hh := step (L+1) he
    have hd := Submodule.finrank_mono (branch_le A x L false)
    have hb := next_bound A x L false
    rw [h.leg,hp] at hd hb
    rw [Fintype.card_unit] at hb
    omega

theorem Graded.recognize (h : Graded (table A x)) (L : ℕ) :
    Determines A x (2*L) ↔ finrank ℂ (ball A x L) ≤ 2*L := by
  constructor
  · intro he
    have hp := (h.even_boundary L).mp he
    have hb := ball_bound A x L
    rw [Fintype.card_unit] at hb
    rw [Nat.even_iff] at hp
    omega
  intro he
  by_contra hn
  have := h.grows _ hn
  omega

theorem Graded.paired (h : Graded (table A x)) (L : ℕ) :
    Determines A x (2*L) ↔ Determines A x (2*L+1) :=
  (h.even_boundary L).trans (h.flat L).symm

theorem Graded.decides_next (h : Graded (table A x)) (N : ℕ) :
    ForcesThrough A x N (N+1) ↔ Determines A x N := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · cases L with
    | zero => exact zero_next.trans initial.symm
    | succ _ => exact even_next
  rw [show 2*L+1+1 = 2*(L+1) by omega]
  exact h.no_delay L

end QGCT.Tomography
