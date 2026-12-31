module

public import QGCT.Interference.Pencil

/-!
# A fixed unitary transition is nonzero exactly on the reachable pairs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

open Polynomial
variable (D : Network α X) (s t : X)

theorem walk_iff : transport (rotate S) D t s ≠ 0 ↔ t ∈ reach S D {s} := by
  refine ⟨walk_local S D s t,?_⟩
  intro h he
  have hh : transport (pencil S) D t s = 0 :=
    (transcendental_iff_injective.mp turn_transcendental)
      (by rw [at_turn,he,map_zero])
  have hp := transport_positive S _ (warm_nonneg S) (warm_pos S) D s t h
  rw [←at_two,hh,map_zero] at hp
  exact (lt_irrefl _) hp

def probability := ‖transport (rotate S) D t s‖^2

theorem total : ∑ y, probability S D s y = 1 :=
  Return.normalized (walk_unitary S D) s

theorem positive_iff : 0 < probability S D s t ↔ t ∈ reach S D {s} := by
  rw [←walk_iff,probability]
  exact ⟨fun h hh => by simp [hh] at h,fun h => pow_pos (norm_pos_iff.mpr h) 2⟩

theorem zero_iff : probability S D s t = 0 ↔ t ∉ reach S D {s} := by
  rw [←walk_iff,probability]
  simp
end QGCT.Interference
