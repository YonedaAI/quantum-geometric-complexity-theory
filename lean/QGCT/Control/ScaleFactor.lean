module

public import QGCT.Control.Price
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An executable rational scale for reading record indices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion

namespace QGCT.Control

open Real

def factor (d : ℕ) : ℕ := ⌈(5/2 : ℚ) / testQ d d⌉₊

def cutoff (d n : ℕ) : ℕ := 4^n * factor d

theorem factor_eq (d : ℕ) : factor d = ⌈(5/2 : ℝ) / base d⌉₊ := by
  have he (n : ℕ) : factor d ≤ n ↔ ⌈(5/2 : ℝ) / base d⌉₊ ≤ n := by
    rw [factor,Nat.ceil_le,Nat.ceil_le,base,← cast_test]
    have h : ((↑((5/2:ℚ) / testQ d d) : ℝ) ≤ ↑(n:ℚ)) ↔
        (5/2:ℚ) / testQ d d ≤ n := Rat.cast_le
    push_cast at h
    exact h.symm
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem factor_bounds (d : ℕ) :
    2*π/3 ≤ factor d * base d ∧ factor d * base d < 32/9 := by
  have hp := base_pos d
  have hl := (div_le_iff₀ hp).mp (Nat.le_ceil ((5/2 : ℝ)/base d))
  have hu := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (show 0 ≤ (5/2 : ℝ)/base d by positivity)) hp)
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hu
  rw [factor_eq]
  have hm : base d ≤ 1 := (bounds d d).2
  constructor <;> linarith [pi_lt_d2]

variable {s : Bool} {i d j n : ℕ}

theorem First.index_even (h : First s i d j) : ∃ n : ℕ, j = 2*n := by
  rcases d.eq_zero_or_pos with rfl|hd
  · exact ⟨0,by by_contra! hn; have := h.silent 0 (by omega); omega⟩
  have hl := hd.trans_le h.heard
  obtain ⟨_,hu,he,_⟩ := reality (w := word j) hl
  have hx := ((legal_iff _ _ _ _ _).mp hu).1.2.1
  change 0 < level s i (word j) at hl
  have hh := hl.trans_le (he.le.trans hx)
  have hi := index_word j
  cases hw : word j with
  | nil => simp [hw,left] at hh
  | cons b v =>
    cases b with
    | false => simp [hw,left] at hh
    | true =>
      exact ⟨v.foldr Nat.bit 1,by simpa [hw,index,Nat.bit_true] using hi.symm⟩

end QGCT.Control
