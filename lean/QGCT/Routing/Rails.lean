module

public import QGCT.Routing.Schedule

/-!
# A fixed array of locally controlled channels for three quantifiers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

abbrev Track (I : Type*) (n : ℕ) := Bool ⊕ (I × Fin (n+1))

def start : Track I n := .inl false
def finish : Track I n := .inl true
def atPos (i : I) (j : Fin (n+1)) : Track I n := .inr (i,j)

abbrev Checks (I : Type*) (n : ℕ) (J : Type*) := I → Fin n → J → Bool

def Valid (B : Checks I n J) := ∃ i, ∀ h, ∃ k, B i h k = true

def allowed (B : Checks I n J) : Set (Track I n) := {x : Track I n | match x with
  | .inl false => True
  | .inl true => Valid B
  | .inr (i,j) => ∀ h : Fin n, h.val < j.val → ∃ k, B i h k = true}

theorem allowed_zero (B : Checks I n J) (i : I) :
    atPos i 0 ∈ allowed B := by
  change ∀ h : Fin n, h.val < 0 → ∃ k, B i h k = true
  simp

theorem allowed_end (B : Checks I n J) (i : I) :
    atPos i (Fin.last n) ∈ allowed B → Valid B :=
  by
    intro hi
    change ∀ j : Fin n, j.val < n → ∃ k, B i j k = true at hi
    exact ⟨i,fun h => hi h h.isLt⟩

theorem adjacent (B : Checks I n J) (i : I) (h : Fin n) (k : J)
    (ht : B i h k = true) :
    atPos i h.castSucc ∈ allowed B ↔ atPos i h.succ ∈ allowed B := by
  change (∀ j : Fin n, j.val < h.val → ∃ k, B i j k = true) ↔
    (∀ j : Fin n, j.val < (h.val+1) → ∃ k, B i j k = true)
  constructor
  · intro hx j hj
    by_cases he : j = h
    · exact he.symm ▸ (show ∃ k, B i h k = true from ⟨k,ht⟩)
    exact hx j (by omega)
  exact fun hx j hj => hx j (by omega)
end QGCT.Routing
