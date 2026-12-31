module

public import QGCT.Tomography.Horizon

/-!
# Observing a system from a state fixed by one reflection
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

variable {I : Type*} {A : Experiment E} {x : I → E} {L : ℕ}

theorem Flat.stable (h : Flat A x L) (b : Bool) {v : E}
    (hv : v ∈ ball A x L) : A.op b v ∈ ball A x L := by
  have hs : Stopped A x L b := le_antisymm ((branch_le ..).trans (le_of_eq h)) (base_le_branch ..)
  rw [← state_span] at hv
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact (stopped_iff _).mp hs j
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

def Stationary (A : Experiment E) (x : I → E) := ∃ b, ∀ i, A.op b (x i) = x i

theorem Stationary.repeat (h : Stationary A x) (L : ℕ) :
    ∃ b, ∀ i, ray A (x i) b (L+1) = ray A (x i) b L := by
  induction L with
  | zero => exact h
  | succ L ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨!b,fun i => ?_⟩
    change A.op (!b) (ray A (x i) (!(!b)) (L+1)) = A.op (!b) (ray A (x i) (!(!b)) L)
    rw [Bool.not_not,hb]

theorem Stationary.stopped (h : Stationary A x) (L : ℕ) :
    ∃ b, Stopped A x L b := by
  obtain ⟨b,hb⟩ := h.repeat L
  refine ⟨b,le_antisymm ?_ (base_le_branch ..)⟩
  rw [branch_eq]
  apply sup_le le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ray A (x i) b (L+1) ∈ ball A x L
  rw [hb]
  exact ray_mem A x L le_rfl b i

theorem Stationary.forces (h : Stationary A x) (L : ℕ) :
    ForcesThrough A x (2*L+1) (2*(L+1)) :=
  let ⟨_,hs⟩ := h.stopped L
  fun _ he => hs.forces he

theorem Stationary.same_horizon (h : Stationary A x) (L : ℕ) :
    Determines A x (2*(L+1)) ↔ Determines A x (2*L+1) :=
  ⟨fun he B hB => he _ (h.forces L B hB),fun he => he.mono (by omega)⟩

theorem Stationary.rank [Fintype I] (h : Stationary A x) (L : ℕ) :
    finrank ℂ (ball A x L) ≤ Fintype.card I * (L+1) := by
  induction L with
  | zero => exact ball_bound A x 0
  | succ L ih =>
    obtain ⟨b,hb⟩ := h.stopped L
    have he := next_bound A x L b
    rw [show branch A x L b = _ from hb] at he
    rw [mul_add _ (L+1) 1,mul_one]
    exact he.trans (Nat.add_le_add_right ih _)

end QGCT.Tomography
