module

public import QGCT.Catalog.Bounded
public import Mathlib.Data.Nat.Log

/-!
# Width of the bounded program catalog

Every finite syntax tree of legal prefixes is counted exactly. In the upper
bound each slot has room for a stop choice and the full five-opcode alphabet.
The width is at most three opcode bits plus two wire addresses per slot.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- The least binary width sufficient to represent all legal programs. -/
def bits (m r : ℕ) : ℕ := Nat.clog 2 (capacity m r)

theorem count_le (m r : ℕ) : count m r ≤ capacity m r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact Nat.le_add_left _ _

theorem capacity_mono (m : ℕ) : Monotone (capacity m) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem capacity_pos (m r : ℕ) : 0 < capacity m r :=
  (show 1 ≤ capacity m 0 from le_rfl).trans (capacity_mono m (Nat.zero_le r))

theorem bits_mono (m : ℕ) : Monotone (bits m) :=
  fun _ _ h => Nat.clog_mono_right _ (capacity_mono m h)

theorem capacity_le (m r : ℕ) : capacity m r ≤ 2 ^ bits m r :=
  Nat.le_pow_clog (by decide) _

theorem letters_le (m : ℕ) (hk : k < r) :
    1 + letters m k ≤ 2 ^ (3 + 2 * Nat.clog 2 (m + r)) := by
  let d := Nat.clog 2 (m + r)
  have hw : m + k ≤ 2 ^ d := (Nat.add_le_add_left hk.le m).trans
    (Nat.le_pow_clog (by decide) _)
  have hh := Nat.mul_le_mul hw hw
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hl : 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.le_mul_self _
  rw [Nat.pow_add, Nat.mul_comm 2 (Nat.clog 2 (m + r)), Nat.pow_mul, Nat.pow_two]
  change 1 + (2 + ((m + k) + 2 * ((m + k) * (m + k)))) ≤ 8 * (2 ^ d * 2 ^ d)
  omega

theorem capacity_bound (m : ℕ) (hk : k ≤ r) :
    capacity m k ≤ (2 ^ (3 + 2 * Nat.clog 2 (m + r))) ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [capacity, count, Nat.pow_succ]
    calc
      _ ≤ capacity m k + capacity m k * letters m k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (count_le m k)) _
      _ = capacity m k * (1 + letters m k) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul (ih (Nat.le_of_succ_le hk)) (letters_le m hk)

/-- At most two wire addresses and three opcode bits per gate. -/
theorem bits_log (m r : ℕ) : bits m r ≤ r * (3 + 2 * Nat.clog 2 (m + r)) := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm r, Nat.pow_mul]
  exact capacity_bound m le_rfl

theorem bits_poly (m r : ℕ) : bits m r ≤ r * (3 + 2 * (m + r)) :=
  (bits_log m r).trans <| Nat.mul_le_mul_left _ <| Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)) _

theorem bits_le (m r : ℕ) : bits m r ≤ r * (4 + 2 * (m + r)) :=
  (bits_poly m r).trans (Nat.mul_le_mul_left _ (by omega))

end QGCT.Catalog
