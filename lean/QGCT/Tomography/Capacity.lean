module

public import QGCT.Tomography.Growth

/-!
# A sharp dimension bound for every finite measurement length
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

variable {I : Type*} [Fintype I] (A : Experiment E) (x : I → E) (L : ℕ)

omit [Fintype I] in
theorem fits (N : ℕ) : Fits (table A x) N A x := fun _ _ _ _ => rfl

theorem even_rank (L : ℕ) :
    (base (table A x) L).rank = finrank ℂ (ball A x L) := by
  rw [← (fits A x (2*L)).base_eq le_rfl,gram_rank,state_span]

theorem odd_rank (L : ℕ) (b : Bool) :
    (double (base (table A x) L) (bridge (table A x) L b)).rank =
      finrank ℂ (branch A x L b) := by
  rw [← doubled (fits A x (2*L+1)).paired,gram_rank]
  rfl

theorem odd_lower :
    finrank ℂ (ball A x (L+1)) ≤ atOdd (table A x) L + Fintype.card I := by
  unfold atOdd
  rw [odd_rank,odd_rank]
  exact (next_bound A x L true).trans (Nat.add_le_add_right (le_max_right _ _) _)

theorem odd_upper : atOdd (table A x) L ≤ Fintype.card I * (2*L+2) := by
  unfold atOdd
  rw [odd_rank,odd_rank]
  exact max_le (branch_cap ..) (branch_cap ..)

theorem cap (N : ℕ) : Possible (table A x) N (Fintype.card I * (N+1)) := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · refine even.mpr ⟨(fits A x _).cancels,?_,?_⟩
    · rw [← (fits A x (2*L)).base_eq le_rfl]
      exact posSemidef_gram _ _
    rw [even_rank]
    exact ball_bound ..
  refine odd.mpr ⟨(fits A x _).cancels,fun b => ⟨?_,?_⟩⟩
  · rw [← doubled (fits A x (2*L+1)).paired]
    exact posSemidef_gram _ _
  rw [odd_rank]
  exact branch_cap ..

open RingWalk

theorem tight_odd (I : Type*) [Fintype I] (L : ℕ) :
    atOdd (table (walk (L+1)) (RingWalk.seeds (I := I) (L+1))) L = Fintype.card I * (2*L+2) := by
  refine le_antisymm (odd_upper ..) ?_
  have h := odd_lower (walk (L+1)) (RingWalk.seeds (I := I) (L+1)) L
  rw [sharp,show Fintype.card I * (2*(L+1)+1) =
      Fintype.card I * (2*L+2) + Fintype.card I by ring] at h
  exact Nat.le_of_add_le_add_right h

theorem tight (I : Type*) [Fintype I] (N : ℕ) :
    ∃ m : Data I, IsLeast {d | Possible m N d} (Fintype.card I * (N+1)) := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · refine ⟨table (walk L) (RingWalk.seeds L),?_⟩
    have h := least_even (fits (walk L) (RingWalk.seeds (I := I) L) (2*L))
    rwa [even_rank,sharp] at h
  refine ⟨table (walk (L+1)) (RingWalk.seeds (L+1)),?_⟩
  have h := least_odd (fits (walk (L+1)) (RingWalk.seeds (I := I) (L+1)) (2*L+1))
  rwa [tight_odd] at h

end QGCT.Tomography
