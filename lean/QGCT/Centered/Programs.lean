module

public import QGCT.Centered.MenuField
public import QGCT.Catalog.Uniform

/-!
# A single gate catalog prices all pools up to an explicit cutoff
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

/-- Neither parameter of this matrix requires a circuit lower bound. -/
def catalog (m a : ℕ) : Menu (BooleanFunction m) (2^a) (2^Catalog.bits m (2^a)) :=
  fun l => Catalog.uniform m (2^a) l.val

theorem catalog_cover (m a : ℕ) :
    Covers (catalog m a) (fun S => min (poolCost S) (2^a)) := by
  intro l S
  exact (not_lt.symm).trans (Catalog.threshold_iff l S)

def programRank (a : ℕ) (S : Pool m) :=
  readout (a:=a) (b:=Catalog.bits m (2^a)) (catalog m a) S

def fixedCost (m a : ℕ) := 2*2^a*(2^Catalog.bits m (2^a)-1)

theorem program_rank (a : ℕ) (S : Pool m) :
    programRank a S = fixedCost m a + min (poolCost S) (2^a) :=
  readout_eq (a:=a) (b:=Catalog.bits m (2^a)) (catalog_cover m a)
    (fun _ => min_le_right _ _) S

theorem empty_rank (m a : ℕ) : programRank a (∅ : Pool m) = fixedCost m a := by
  have hz : poolCost (∅ : Pool m) = 0 := Nat.eq_zero_of_le_zero
    (((optimalPrice m).mono (Set.empty_subset (inputs m))).trans (optimalPrice m).free.le)
  rw [program_rank,hz,zero_min,add_zero]

theorem single_rank (a : ℕ) (f : BooleanFunction m) :
    programRank a {f} = fixedCost m a + min (complexity interpretation (single f)) (2^a) := by
  rw [program_rank,← optimalPrice_singleton]
  rfl

theorem program_test (a : ℕ) (S : Pool m) {r : ℕ} (hr : r < 2^a) :
    fixedCost m a + r < programRank a S ↔ r < poolCost S := by
  rw [program_rank,Nat.add_lt_add_iff_left,lt_min_iff]
  exact and_iff_left hr

def width (m a : ℕ) := a + Catalog.bits m (2^a) + 1

theorem width_bound (m a : ℕ) :
    width m a ≤ a + 2^a * (3 + 2 * Nat.clog 2 (m + 2^a)) + 1 :=
  Nat.add_le_add_right (Nat.add_le_add_left (Catalog.bits_log m (2^a)) a) 1
end QGCT.Centered
