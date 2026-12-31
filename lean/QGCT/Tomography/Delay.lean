module

public import QGCT.Tomography.Fork

/-!
# Exact criterion for a one-sample delay in identifiability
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

variable {I : Type*} {A : Experiment E} {x : I → E} {L : ℕ} {b : Bool}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {B : Experiment F} {y : I → F}

theorem Stopped.restrict (h : Stopped A x L b) (he : Fits (table A x) (2*L+1) B y) :
    sides A x B y L b ≤ twin A x B y L := by
  have hd := (doubled (fits A x (2*L+1)).paired b).trans (doubled he.paired b).symm
  apply restrict_graph hd (first_le ..)
  rw [state_span]
  exact le_of_eq h

theorem Stopped.contains (h : Stopped A x L b) (he : Fits (table A x) (2*L+1) B y) :
    twin A x B y (L+1) ≤ sides A x B y L (!b) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,w,hw⟩,rfl⟩
  cases w with
  | nil => exact first_le A x B y L (!b) (graph_mem (state A x L) (state B y L) (i,⟨[],Nat.zero_le _⟩))
  | cons c w =>
    have hl : w.length ≤ L := Nat.le_of_succ_le_succ hw
    let p : Index I L := (i,⟨w,hl⟩)
    have hs (a : Bool) := graph_mem (pairVec A (state A x L) a)
      (pairVec B (state B y L) a) (true,p)
    by_cases hc : c = b
    · subst c
      exact first_le A x B y L (!b) (h.restrict he (hs b))
    have hx : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact hs (!b)

theorem Stopped.forces (h : Stopped A x L b) (he : Fits (table A x) (2*L+1) B y) :
    Fits (table A x) (2*(L+1)) B y := by
  apply read_base
  rw [← (fits A x (2*(L+1))).base_eq le_rfl]
  have hd := (doubled (fits A x (2*L+1)).paired (!b)).trans (doubled he.paired (!b)).symm
  have hp (p : Index I (L+1)) :=
    h.contains he (graph_mem (state A x (L+1)) (state B y (L+1)) p)
  ext i j
  exact (matched hd (hp i) (hp j)).symm

theorem odd_next [Fintype I] : ForcesThrough A x (2*L+1) (2*(L+1)) ↔ ∃ c, Stopped A x L c :=
  ⟨fork,fun ⟨_,h⟩ _ he => h.forces he⟩

theorem one_tick [Fintype I] :
    (ForcesThrough A x (2*L+1) (2*(L+1)) ∧ ¬ Determines A x (2*L+1)) ↔
      ∃ c, Stopped A x L c ∧ ¬ Stopped A x L (!c) := by
  rw [odd_next,odd_unique]
  constructor
  · rintro ⟨⟨c,h⟩,hn⟩
    refine ⟨c,h,fun hh => hn ?_⟩
    rw [Flat,children A x L c,show branch A x L c = _ from h,
      show branch A x L (!c) = _ from hh,sup_idem]
  rintro ⟨c,h,hn⟩
  exact ⟨⟨c,h⟩,fun hf => hn (le_antisymm ((branch_le ..).trans (le_of_eq hf))
    (base_le_branch ..))⟩

end QGCT.Tomography
