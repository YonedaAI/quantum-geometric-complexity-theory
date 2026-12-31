module

public import QGCT.Gap.FullBlocks

/-!
# Series composition of parity computations

Index the cost by the number of binary XOR mergers. The
ordinary optimum is additive, whereas every finite batch and
the unrestricted limiting price are subadditive.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Lift

def first (k m : ℕ) (x : BitString (k+1+m)) : BitString (k+1) :=
  fun i => x (Fin.castAdd m i)

def rest (k m : ℕ) (x : BitString (k+1+m)) : BitString (m+1) :=
  Fin.cons (parity (k+1) (first k m x)) (fun i => x (Fin.natAdd (k+1) i))

theorem parity_rest (k m : ℕ) : parity (m+1) ∘ rest k m = parity (k+1+m) := by
  funext x
  rw [Function.comp_apply,parity,parityOn_eq_sum,Fin.sum_univ_succ,
    parity,parityOn_eq_sum,Fin.sum_univ_add (a := k+1) (b := m)]
  simp [rest,first,parity,parityOn_eq_sum]

theorem rest_coordinates (k m : ℕ) :
    Voting.coordinates (rest k m) ⊆ inputs (k+1+m) ∪ {parity (k+1) ∘ first k m} := by
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact Or.inr rfl
  | succ j => exact Or.inl ⟨Fin.natAdd (k+1) j,funext fun x => by simp [rest]⟩

theorem series (k m N : ℕ) :
    batchCost {parity (k+m+1)} N ≤ batchCost {parity (k+1)} N + batchCost {parity (m+1)} N := by
  rw [show k+m+1 = k+1+m by omega,← parity_rest]
  apply (Voting.batch_singleton _ _ _).trans
  apply Nat.add_le_add_right
  exact (batch_relative (rest_coordinates k m) N).trans (batch_project (first k m)
    (by rintro _ ⟨i,rfl⟩; exact ⟨Fin.castAdd m i,rfl⟩) _ _)

end QGCT.Gap.Slices.Full
