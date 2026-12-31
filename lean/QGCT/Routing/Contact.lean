module

public import QGCT.Cycles.RoutePrice

/-!
# Local equality switches for a single Boolean test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

/-- A single bit controls exactly one possible crossing. -/
def contact [DecidableEq X] (a b : X) (z : Bool) : Stage Unit X where
  key x := if x = b then a else x
  bit _ x := if x = b then !z else false

variable [DecidableEq X] {a b x y : X} {z : Bool}

theorem active (hz : z = true) :
    (contact a b z).tag Set.univ a = (contact a b z).tag Set.univ b := by
  simp [Stage.tag,contact,hz]

theorem passage (h : (contact a b z).tag Set.univ x = (contact a b z).tag Set.univ y) :
    x = y ∨ (z = true ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) := by
  have hk := congrArg Prod.fst h
  have hb := congrFun (congrArg Prod.snd h) ()
  by_cases hx : x = b <;> by_cases hy : y = b <;>
    simp [Stage.tag,contact,hx,hy] at hk hb ⊢ <;> grind

def Respects (R : Set X) (g : Stage Unit X) :=
  ∀ x y, g.tag Set.univ x = g.tag Set.univ y → (x ∈ R ↔ y ∈ R)

theorem respects (R : Set X) (he : z = true → (a ∈ R ↔ b ∈ R)) :
    Respects R (contact a b z) := by
  intro x y h
  rcases passage h with rfl|⟨hz,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rfl
  · exact he hz
  exact (he hz).symm
end QGCT.Routing
