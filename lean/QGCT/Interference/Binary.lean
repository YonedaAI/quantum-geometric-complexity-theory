module

public import QGCT.Interference.Floor

/-!
# Each switch moves at most two tracks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

open Routing

theorem binary_block (a b x : X) (z : Bool) :
    (block Set.univ (contact a b z) x).card ≤ 2 := by
  by_cases ha : x = a ∨ x = b
  · have h : block Set.univ (contact a b z) x ⊆ {a,b} := by
      intro y hy
      have hv := passage ((mem_block _ _ _ _).mp hy)
      simp only [mem_insert,mem_singleton]
      grind
    refine (Finset.card_le_card h).trans ?_
    by_cases hab : a=b <;> simp [hab]
  have h : block Set.univ (contact a b z) x ⊆ {x} := by
    intro y hy
    have hv := passage ((mem_block _ _ _ _).mp hy)
    simp only [mem_singleton]
    grind
  exact (Finset.card_le_card h).trans (by simp)

theorem passes_width (D : Network Unit X) (c b : ℕ) (h : Width Set.univ D b) :
    Width Set.univ (passes D c) b := by
  induction c with
  | zero => simp [Width,passes]
  | succ c ih =>
    intro g hg
    rw [passes,List.mem_append] at hg
    exact hg.elim (ih g) (h g)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ} (B : Checks I n J)

theorem narrow : Width Set.univ (channels B) 2 := by
  apply passes_width
  intro g hg x
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
  rcases p with (i|i)|⟨i,j,k⟩ <;> exact binary_block _ _ x _

theorem channel_bound (h : Valid B) :
    ((2:ℝ)⁻¹)^(2*(channels B).length) ≤ post Set.univ (channels B) start finish := by
  simpa only [Nat.cast_ofNat] using
    post_bound Set.univ (channels B) start finish (narrow B) ((validity B).mpr h)
end QGCT.Interference
