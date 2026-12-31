module

public import QGCT.Tomography.Splitting

/-!
# Odd moment cancellation quantizes the growth of the reachable space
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

variable {I : Type*} {A : Experiment E} {x : I → E}

/-- A selection rule stated entirely in terms of the measured data. -/
def Graded (m : Data I) := ∀ i j w, w.length % 2 = 1 → m i j w = 0

def evenWord (b : Bool) (w : List Bool) := if w.length % 2 = 0 then w else b::w

theorem evenWord_length (b : Bool) (w : List Bool) : (evenWord b w).length % 2 = 0 := by
  unfold evenWord
  split
  · assumption
  rw [List.length_cons]
  omega

theorem Graded.balanced [Fintype I] (h : Graded (table A x)) (L : ℕ) (b : Bool) :
    Even (finrank ℂ (branch A x L b)) := by
  let y := fun j : Index I L => run A (x j.1) (evenWord b j.2.val)
  apply paired_even A b (state A x L) y
  · intro j
    unfold y evenWord
    split
    · exact Or.inl rfl
    exact Or.inr rfl
  intro j k
  change ⟪run A (x j.1) (evenWord b j.2.val), run A (x k.1) (b::evenWord b k.2.val)⟫_ℂ = 0
  rw [move_left]
  apply h
  rw [List.length_append,List.length_reverse,List.length_cons]
  have := evenWord_length b j.2.val
  have := evenWord_length b k.2.val
  omega

variable {u : Unit → E} {L : ℕ}

theorem Graded.leg (h : Graded (table A u)) (L : ℕ) (b : Bool) :
    finrank ℂ (branch A u L b) =
      finrank ℂ (ball A u L) + finrank ℂ (ball A u L) % 2 := by
  have h₁ := h.balanced L b
  have h₂ := Submodule.finrank_mono (base_le_branch A u L b)
  have h₃ := branch_bound A u L b
  rw [Nat.even_iff] at h₁
  rw [Fintype.card_unit] at h₃
  omega

theorem Graded.stopped (h : Graded (table A u)) (L : ℕ) (b : Bool) :
    Stopped A u L b ↔ Even (finrank ℂ (ball A u L)) := by
  rw [stop_rank,legRank,coreRank,odd_rank,even_rank,h.leg,Nat.even_iff]
  omega

theorem Graded.flat (h : Graded (table A u)) (L : ℕ) :
    Determines A u (2*L+1) ↔ Even (finrank ℂ (ball A u L)) := by
  rw [unique_odd_rank]
  simp_rw [← stop_rank,h.stopped]
  simp

theorem Graded.no_delay (h : Graded (table A u)) (L : ℕ) :
    ForcesThrough A u (2*L+1) (2*(L+1)) ↔ Determines A u (2*L+1) := by
  rw [odd_next,h.flat]
  simp_rw [h.stopped]
  simp

end QGCT.Tomography
