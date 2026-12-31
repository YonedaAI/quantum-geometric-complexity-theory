module

public import QGCT.Tomography.Twist

/-!
# Two growing branches permit incompatible measurements at the next sample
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

open Submodule
open scoped Submodule

variable {I : Type*} {A : Experiment E} {x : I → E} {L : ℕ}

def Stopped (A : Experiment E) (x : I → E) (L : ℕ) (b : Bool) :=
  branch A x L b = ball A x L

theorem stopped_iff (b : Bool) : Stopped A x L b ↔
    ∀ j, A.op b (state A x L j) ∈ ball A x L := by
  constructor
  · intro h j
    rw [← show branch A x L b = ball A x L from h]
    exact subset_span ⟨(true,j),rfl⟩
  intro h
  apply le_antisymm _ (base_le_branch ..)
  apply span_le.mpr
  rintro _ ⟨⟨c,j⟩,rfl⟩
  cases c
  · exact reached A x _ _ j.2.property
  exact h j

theorem fork [Fintype I] (h : ForcesThrough A x (2*L+1) (2*(L+1))) :
    ∃ b, Stopped A x L b := by
  by_contra! he
  have grow (b : Bool) := not_forall.mp (mt (stopped_iff (A := A) (x := x) (L := L) b).mpr (he b))
  obtain ⟨i,hi⟩ := grow false
  obtain ⟨j,hj⟩ := grow true
  obtain ⟨u,hu,ha,hb⟩ := shares_component hi hj
  have hd : ball A x L ≤ (ℂ ∙ u)ᗮ :=
    fun _ hv => mem_orthogonal_singleton_iff_inner_left.mpr (inner_right_of_mem_orthogonal hv hu)
  exact changes_cross ha hb (fixes_cross true h hd i j)

theorem flat_of_later [Fintype I] (h : ForcesThrough A x (2*L+1) (2*(L+1)+1)) :
    Flat A x L := by
  have hf := full_of_next (L := L) (h.mono (by omega) le_rfl)
  obtain ⟨b,hb⟩ := fork (L := L) (h.mono le_rfl (by omega))
  exact (hf b).symm.trans hb

theorem odd_later [Fintype I] :
    ForcesThrough A x (2*L+1) (2*(L+1)+1) ↔ Determines A x (2*L+1) :=
  ⟨fun h => (flat_of_later h).determines,fun h => h.through _⟩

theorem odd_unique [Fintype I] : Determines A x (2*L+1) ↔ Flat A x L :=
  ⟨fun h => flat_of_later (h.through _),Flat.determines⟩

end QGCT.Tomography
