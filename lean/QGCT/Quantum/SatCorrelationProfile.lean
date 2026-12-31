module

public import QGCT.Quantum.SatCorrelationInformation

/-!
# Identical numbers of changing controls on every input edge
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}

namespace Layout

variable (π : Layout n k r)
def ones (b : Bool) : ℕ := if b then 1 else 0

def weight (c : Record k r) :=
  (∑ j, (ones (c.1 j).1 + ones (c.1 j).2.1 + ones (c.1 j).2.2)) +
    (ones c.2.1 + ones c.2.2.1) + ∑ i, ones (c.2.2.2 i)

def unit (i : Fin n) : BitString n := fun j => decide (j = i)

private lemma pair_weight (i : Fin n) :
    ones (∑ j, π.left true (unit i) j) + ones (∑ j, π.right true (unit i) j) =
    ones (∑ j, π.left false (unit i) j) + ones (∑ j, π.right false (unit i) j) := by
  obtain ⟨(⟨j,u⟩|l),rfl⟩ := π.surjective i
  · have hb (m) : (∑ z, π.left m (unit (π (.inl (j,u)))) z) =
        π.left m (unit (π (.inl (j,u)))) j := by
      rw [sum_eq_single j]
      · intro z _ hz
        simp [left,unit,bit,hz,Bool.add_eq_xor]
        rfl
      simp
    have hc (m) : (∑ z, π.right m (unit (π (.inl (j,u)))) z) =
        π.right m (unit (π (.inl (j,u)))) j := by
      rw [sum_eq_single j]
      · intro z _ hz
        simp [right,unit,bit,hz,Bool.add_eq_xor]
        rfl
      simp
    simp only [hb,hc]
    fin_cases u <;> simp [left,right,ones,bit,unit,Bool.add_eq_xor]
  simp [left,right,bit,unit,Bool.add_eq_xor]

/-- The total number of changing output bits agrees at each edge
separately. This counts every transmitted control, including both
aggregate checks, even though they need not be independent. -/
theorem same_changes (x : BitString n) (i : Fin n) :
    weight (π.view true x + π.view true (Function.update x i (!(x i)))) =
    weight (π.view false x + π.view false (Function.update x i (!(x i)))) := by
  have he : x + Function.update x i (!(x i)) = unit i := by
    funext j
    by_cases h : j = i
    · subst j;simp [unit,Bool.add_eq_xor]
    simp [h,unit,Bool.add_eq_xor]
  rw [← view_add,← view_add,he,weight,weight]
  simp only [view,pair_weight]

end Layout

end QGCT.Quantum.SatCorrelation
