module

public import QGCT.Catalog.Syntax

/-!
# An initial segment of programs in order of gate count

The size cutoff adds one block of codes for each new permissible length.
The old indices keep their programs when the cutoff increases.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- An actual syntactic program with at most `r` gates. -/
structure Entry (m r : ℕ) where
  size : ℕ
  bound : size ≤ r
  program : Program signature m size

def Entry.extend (e : Entry m r) (h : r ≤ k) : Entry m k :=
  ⟨e.size, e.bound.trans h, e.program⟩

/-- The exact size of the truncated syntax catalog. -/
def capacity (m : ℕ) : ℕ → ℕ
  | 0 => count m 0
  | r + 1 => capacity m r + count m (r + 1)

def emptyCode (m : ℕ) : Entry m 0 ≃ Program signature m 0 where
  toFun e := Nat.eq_zero_of_le_zero e.bound ▸ e.program
  invFun p := ⟨0, le_rfl, p⟩
  left_inv := by
    rintro ⟨s,h,p⟩
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  right_inv _ := rfl

/-- Split off the last permitted length. -/
def splitCode (m r : ℕ) : Entry m (r + 1) ≃ Entry m r ⊕ Program signature m (r + 1) where
  toFun e :=
    if h : e.size ≤ r then Sum.inl ⟨e.size, h, e.program⟩
    else Sum.inr ((show e.size = r + 1 from by have := e.bound; omega) ▸ e.program)
  invFun
    | .inl e => e.extend (Nat.le_succ _)
    | .inr p => ⟨r + 1, le_rfl, p⟩
  left_inv := by
    rintro ⟨s,h,p⟩
    by_cases hh : s ≤ r
    · simp only [hh, dite_true]
      rfl
    obtain rfl : s = r + 1 := by omega
    simp only [hh, dite_false]
  right_inv := by
    rintro (⟨s,h,p⟩|p)
    · simp [Entry.extend,h]
    · simp

/-- A constructive enumeration using only sums and products of finite indices. -/
def code (m : ℕ) : (r : ℕ) → Entry m r ≃ Fin (capacity m r)
  | 0 => (emptyCode m).trans (programCode m 0)
  | r + 1 => (splitCode m r).trans
      (((code m r).sumCongr (programCode m (r + 1))).trans finSumFinEquiv)

theorem code_extend_succ (e : Entry m r) :
    (code m (r + 1) (e.extend (Nat.le_succ _))).val = (code m r e).val := by
  simp [code, splitCode, Entry.extend, e.bound]
  rfl

theorem code_extend (e : Entry m r) (h : r ≤ k) :
    (code m k (e.extend h)).val = (code m r e).val := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih => exact (code_extend_succ (e.extend h)).trans ih

end QGCT.Catalog
