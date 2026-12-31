module

public import QGCT.Cycles.Tracks
public import QGCT.Masking.QueryVectorSupportRank

/-!
# Conserved track labels give field-independent upper bounds
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem rank_le_of_conserved [Fintype Y] (σ : Equiv.Perm I)
    (g : I → Y) (hg : Function.Surjective g) (hs : ∀ i, g (σ i)=g i) :
    (basisMap K σ - 1).rank + Fintype.card Y ≤ Fintype.card I := by
  let f : Langlands.Cycles σ → Y := Quotient.lift g
    (fun _ _ h => equal_on_orbit σ hs h)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨i,rfl⟩ := hg y
    exact ⟨Quotient.mk _ i,rfl⟩
  exact (Nat.add_le_add_left (Fintype.card_le_of_surjective f hf) _).trans_eq
    (rank_add_orbits σ)

def ranks (K : Type*) [Field K] (P : BinaryPool α I J) (S : Set α) : Set ℕ :=
  {r | ∃ A : GL I K, LabelSupport (P.source S) (P.target S) A.val ∧ (A.val-1).rank=r}

variable {D : Network α X} {π : Equiv.Perm X}
    [Fintype X] [DecidableEq X]

theorem Conserves.upper [Fintype Y] (h : Conserves D π S Y) (K : Type*) [Field K] :
    ∃ r ∈ ranks K (labels D π) S, r + Fintype.card Y ≤
      (D.length+1)*Fintype.card X := by
  obtain ⟨σ,hs,g,hg,he⟩ := h
  have hp : LabelSupport ((labels D π).source S) ((labels D π).target S)
      (basisPerm K σ.symm).val := by
    intro y x hx
    have h : y=σ.symm x := by
      by_contra h
      exact hx (by simp [h])
    rw [h,← hs,Equiv.apply_symm_apply]
  refine ⟨_,⟨_,hp,rfl⟩,?_⟩
  have ht := rank_le_of_conserved (K:=K) σ.symm g hg
    (fun i => by simpa only [Equiv.apply_symm_apply] using (he (σ.symm i)).symm)
  simpa [Row] using ht


end Switching

end QGCT.Cycles
