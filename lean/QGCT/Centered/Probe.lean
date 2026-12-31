module

public import QGCT.Centered.Explicit

/-!
# One additional rank detects failure of every program within budget
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

/-- One level, one lap bit and one syntactic address. -/
def candidates (m r : ℕ) : Menu (BooleanFunction m) (2^0) (2^Catalog.bits m r) :=
  fun _ => Catalog.covers m r

def over (r : ℕ) (S : Pool m) := if r < poolCost S then 1 else 0

theorem candidates_cover (m r : ℕ) : Covers (candidates m r) (over r) := by
  intro a S
  change over r S ≤ a.val ↔ ∃ i, S ⊆ Catalog.covers m r i
  have h : a.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)
  rw [← Catalog.cover_iff,h,over]
  split <;> omega

def floorRank (m r : ℕ) := 2 * (2^Catalog.bits m r - 1)

def probe (r : ℕ) (S : Pool m) :=
  readout (a:=0) (b:=Catalog.bits m r) (candidates m r) S

theorem probe_eq (r : ℕ) (S : Pool m) :
    probe r S = floorRank m r + if r < poolCost S then 1 else 0 := by
  have hb (U : Pool m) : over r U ≤ 2^0 := by unfold over; split <;> decide
  have he := readout_eq (a:=0) (b:=Catalog.bits m r) (candidates_cover m r) hb S
  simpa only [probe,over,pow_zero,mul_one,floorRank] using he

theorem probe_singleton (r : ℕ) (f : BooleanFunction m) :
    probe r {f} = floorRank m r + 1 ↔ r < complexity interpretation (single f) := by
  have he : poolCost {f} = complexity interpretation (single f) := optimalPrice_singleton f
  rw [probe_eq,he]
  split <;> omega

theorem probe_low (r : ℕ) (f : BooleanFunction m) :
    probe r {f} = floorRank m r ↔ complexity interpretation (single f) ≤ r := by
  have he : poolCost {f} = complexity interpretation (single f) := optimalPrice_singleton f
  rw [probe_eq,he]
  split <;> omega
end QGCT.Centered
