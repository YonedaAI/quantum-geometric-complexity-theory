module

public import QGCT.Quantum.SatEntropyBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Variable sets with a per-name overhead

The payload of a natural name costs eight times its binary length.
Framing adds a fixed charge per distinct name. The charge is allowed
to vary so we can compare the raw decoder with canonical inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical

namespace QGCT.NameGrowth

def cost (c : ℕ) (S : Finset ℕ) : ℕ := ∑ v ∈ S, (8 * v.size + c)

def family (c L : ℕ) : Finset (Finset ℕ) :=
  ((range (2^L)).powerset).filter fun S => cost c S ≤ L

def number (c L : ℕ) : ℕ := (family c L).card

lemma mem_family {c L : ℕ} {S : Finset ℕ} : S ∈ family c L ↔ cost c S ≤ L := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro v hv
  have hh := (single_le_sum (f:=fun j : ℕ => 8 * j.size + c)
    (fun _ _ => Nat.zero_le _) hv).trans h
  exact mem_range.mpr (Nat.size_le.mp (by omega))

lemma number_pos (c L : ℕ) : 0 < number c L :=
  card_pos.mpr ⟨∅, mem_family.mpr (by simp [cost])⟩

lemma number_mono (c : ℕ) : Monotone (number c) := by
  intro m n h
  exact card_le_card fun _ hs => mem_family.mpr ((mem_family.mp hs).trans h)

/-- In the natural logarithm, the optimal number of names is near
scale c times the square root of the input budget. -/
def scale (c : ℕ) : ℝ := exp (-(c : ℝ) * log 2 / 16) / 4

lemma scale_pos (c : ℕ) : 0 < scale c := by unfold scale; positivity

def correction (c : ℕ) : ℝ := 2 * scale c / log 2

end QGCT.NameGrowth
