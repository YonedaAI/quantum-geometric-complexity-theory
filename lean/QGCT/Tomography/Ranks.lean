module

public import QGCT.Tomography.Delay

/-!
# Rank tests for finite identification and the first undetermined entry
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

variable {I : Type*} [Fintype I] {A : Experiment E} {x : I → E} {L : ℕ} {b : Bool}

def coreRank (m : Data I) (L : ℕ) := (base m L).rank
def legRank (m : Data I) (L : ℕ) (b : Bool) :=
  (double (base m L) (bridge m L b)).rank

theorem stop_rank : Stopped A x L b ↔ legRank (table A x) L b = coreRank (table A x) L := by
  rw [legRank,coreRank,odd_rank,even_rank]
  exact ⟨fun h => congrArg (fun U : Submodule ℂ E => finrank ℂ U) h,
    fun h => (Submodule.eq_of_le_of_finrank_eq (base_le_branch ..) h.symm).symm⟩

theorem unique_even_rank : Determines A x (2*(L+1)) ↔
    ∀ b, legRank (table A x) L b = coreRank (table A x) (L+1) := by
  rw [even_unique,FullStep]
  apply forall_congr'
  intro b
  rw [legRank,coreRank,odd_rank,even_rank]
  exact ⟨congrArg (fun U : Submodule ℂ E => finrank ℂ U),
    Submodule.eq_of_le_of_finrank_eq (branch_le ..)⟩

theorem unique_odd_rank : Determines A x (2*L+1) ↔
    ∀ b, legRank (table A x) L b = coreRank (table A x) L := by
  rw [odd_unique]
  simp_rw [← stop_rank]
  constructor
  · intro h b
    exact le_antisymm ((branch_le ..).trans (le_of_eq h)) (base_le_branch ..)
  intro h
  rw [Flat,children A x L true,show branch A x L true = _ from h true,
    show branch A x L (!true) = _ from h (!true),sup_idem]

theorem next_odd_rank : ForcesThrough A x (2*L+1) (2*(L+1)) ↔
    ∃ b, legRank (table A x) L b = coreRank (table A x) L := by
  simp_rw [odd_next,← stop_rank]

theorem plateau : Determines A x (2*L+1) ↔
    coreRank (table A x) (L+1) = coreRank (table A x) L := by
  rw [odd_unique,Flat,coreRank,coreRank,even_rank,even_rank]
  exact ⟨congrArg (fun U : Submodule ℂ E => finrank ℂ U),
    fun h => (Submodule.eq_of_le_of_finrank_eq (monotone_ball ..) h.symm).symm⟩

end QGCT.Tomography
