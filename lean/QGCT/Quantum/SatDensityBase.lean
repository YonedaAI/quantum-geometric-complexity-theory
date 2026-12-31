module

public import QGCT.Quantum.SatEntropySharp

/-!
# A finite coding problem for variable sets on unit formulas

Splitting a variable name may leave one part in each block.  Even when
these parts collide with existing names, recording both parts and the
cut position leaves only a bounded ambiguity about the original set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Quantum.SatEntropy

def unitCost (v : ℕ) : ℕ := 8 * v.size + 11

def weightOf (S : Finset ℕ) : ℕ := ∑ v ∈ S, unitCost v

def Repair (n : ℕ) (S T : Finset ℕ) : Prop :=
  ∃ k ≤ n, ∃ a ∈ insert 0 T, ∃ b ∈ insert 0 T,
    S ⊆ insert (a + 2^k*b) T ∧ T ⊆ insert 0 (insert 1 (insert a (insert b S)))

def budgetSets (n : ℕ) : Finset (Finset ℕ) :=
  ((range (2^n)).powerset).filter fun S => weightOf S ≤ n

lemma weight_card (S : Finset ℕ) : S.card ≤ weightOf S := by
  calc
    S.card = ∑ _v ∈ S, (1:ℕ) := by simp
    _ ≤ weightOf S := sum_le_sum fun i _ => by unfold unitCost; omega

lemma mem_budgetSets {S : Finset ℕ} {n : ℕ} : S ∈ budgetSets n ↔ weightOf S ≤ n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro v hv
  have hh := (single_le_sum (f:=unitCost) (fun _ _ => Nat.zero_le _) hv).trans h
  unfold unitCost at hh
  exact mem_range.mpr (Nat.size_le.mp (by omega))

end QGCT.Quantum.SatEntropy
