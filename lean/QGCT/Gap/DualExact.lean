module

public import QGCT.Gap.DualTransfer

/-!
# The exact two-row profile formula for every Boolean system

A self-dual system needs exactly its ordinary inversion count.
Otherwise add one to the smaller inversion count of the two
self-dual extensions. The formula includes empty pools and no-input
systems without exceptions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S : Pool n}

theorem nondual_exact (hs : ¬ DualPool S) :
    profileCost 2 S =
      1 + min (inversions (dualSystem false S)) (inversions (dualSystem true S)) := by
  apply le_antisymm
  · rw [min_def]
    split
    · exact dualSystem_upper false S
    exact dualSystem_upper true S
  obtain ⟨a,ha⟩ := (dual_bounds S).2 hs
  cases a <;> omega

theorem two_row_exact (S : Pool n) :
    profileCost 2 S = if DualPool S then inversions S else
      1 + min (inversions (dualSystem false S)) (inversions (dualSystem true S)) := by
  split
  · exact dual_exact ‹_›
  exact nondual_exact ‹_›

theorem dualSystem_comparison (a : Bool) (S : Pool n) :
    inversions (dualSystem a S) ≤ profileCost 2 S ∧
      profileCost 2 S ≤ inversions (dualSystem a S) + 1 :=
  ⟨(dual_bounds S).1 a,by rw [Nat.add_comm]; exact dualSystem_upper a S⟩

theorem nondual_le_iff (hs : ¬ DualPool S) (k : ℕ) :
    profileCost 2 S ≤ k+1 ↔ ∃ a : Bool, inversions (dualSystem a S) ≤ k := by
  rw [nondual_exact hs,Nat.add_comm 1,Nat.add_le_add_iff_right,min_le_iff]
  exact ⟨fun h => h.elim (fun hh => ⟨false,hh⟩) (fun hh => ⟨true,hh⟩),
    fun ⟨a,ha⟩ => by cases a; exact Or.inl ha; exact Or.inr ha⟩

theorem two_row_single (f : BooleanFunction n) :
    profileCost 2 {f} = if SelfDual f then inversions {f} else
      1 + min (inversions {dualWire false f}) (inversions {dualWire true f}) := by
  rw [two_row_exact]
  simp [DualPool,dualSystem]

end QGCT.Gap.Slices
