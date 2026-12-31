module

public import QGCT.Catalog.Bits
public import QGCT.Transfer.Prices

/-!
# Syntactic catalog of available Boolean pools

Each binary index denotes a real program. The unused suffix denotes the
empty program. The decoder is independent of the price table, the target
pool, and the behavior of the represented Boolean functions.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- Every legal program has a canonical address. -/
def encode (e : Entry m r) : Fin (2 ^ bits m r) :=
  (code m r e).castLE (capacity_le m r)

/-- A total decoder. Extra indices denote the empty program. -/
def decode (m r : ℕ) (i : Fin (2 ^ bits m r)) : Entry m r :=
  if h : i.val < capacity m r then (code m r).symm ⟨i.val, h⟩ else
    ⟨0, Nat.zero_le _, .empty⟩

@[simp] theorem decode_encode (e : Entry m r) : decode m r (encode e) = e := by
  simp [decode, encode, (code m r e).isLt]

theorem decode_surjective (m r : ℕ) : Function.Surjective (decode m r) :=
  fun e => ⟨encode e, decode_encode e⟩

/-- Minimality refers to covering *syntax*, as opposed to identifying
programs with the same behavior. -/
theorem minimal_bits {b : ℕ} {D : Fin (2 ^ b) → Entry m r} (h : Function.Surjective D) :
    bits m r ≤ b := by
  apply Nat.clog_le_of_le_pow
  simpa using Fintype.card_le_of_surjective (code m r ∘ D) ((code m r).surjective.comp h)

/-- All input and gate functions of the decoded program. -/
def covers (m r : ℕ) (i : Fin (2 ^ bits m r)) : Pool m :=
  available interpretation (decode m r i).program

theorem covers_program (m r : ℕ) (i : Fin (2 ^ bits m r)) :
    ∃ k ≤ r, ∃ p : Program signature m k, covers m r i = available interpretation p :=
  ⟨_, (decode m r i).bound, _, rfl⟩

@[simp] theorem covers_encode (e : Entry m r) :
    covers m r (encode e) = available interpretation e.program := by
  rw [covers, decode_encode]

/-- Every bounded syntactic program occurs, with its entire available pool. -/
theorem program_covers (p : Program signature m k) (h : k ≤ r) :
    ∃ i, covers m r i = available interpretation p :=
  ⟨encode ⟨k,h,p⟩, covers_encode ⟨k,h,p⟩⟩

theorem covers_cost (m r : ℕ) (i : Fin (2 ^ bits m r)) :
    poolCost (covers m r i) ≤ r :=
  (poolCost_le (decode m r i).program (Set.Subset.refl _)).trans (decode m r i).bound

theorem cover_iff (m r : ℕ) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, S ⊆ covers m r i := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := poolCost_spec S
    obtain ⟨i, hi⟩ := program_covers p h
    exact ⟨i, hi.symm ▸ hp⟩
  · rintro ⟨i, hi⟩
    exact (poolCost_le (decode m r i).program hi).trans (decode m r i).bound

end QGCT.Catalog
