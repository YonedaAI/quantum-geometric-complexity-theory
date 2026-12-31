module

public import QGCT.Catalog.Abundance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The additive deficit in global menu width is logarithmic

For N Boolean functions, the minimum width for representing every
threshold of the entire shared gate price is N minus a term of order
log₂ N. This concerns exact threshold menus. It is not a circuit lower
bound for an individual function.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- Squaring the recurrence avoids real estimates for the central coefficient. -/
theorem central_square (n : ℕ) : n.centralBinom^2 * (2*n+1) ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _
      (show 0 < (n+1)^2 from Nat.pow_pos (Nat.succ_pos _))
    rw [← Nat.mul_assoc,← Nat.mul_pow,Nat.succ_mul_centralBinom_succ]
    calc
      _ = n.centralBinom^2 * (2*n+1) * (4 * (2*n+1) * (2*n+3)) := by ring
      _ ≤ 16^n * (16*(n+1)^2) :=
        Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by rw [Nat.pow_succ]; ring

theorem central_width {a n : ℕ} (hn : 1 ≤ n) (he : 2*a = n) :
    Nat.clog 2 (2^(n-1)).centralBinom + a ≤ 2^n := by
  have hh : a ≤ 2^n := (show a ≤ n by omega).trans Nat.lt_two_pow_self.le
  have hp : 2 * 2^(n-1) = 2^n := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  apply (Nat.le_sub_iff_add_le hh).mp
  apply Nat.clog_le_of_le_pow
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^a from Nat.pow_pos (by decide))
  rw [Nat.pow_sub_mul_pow 2 hh]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul', he]
  have hi := central_square (2^(n-1))
  rw [hp] at hi
  refine (Nat.mul_le_mul_left _ (Nat.le_succ (2^n))).trans (hi.trans ?_)
  rw [show 16 = 2^4 by decide, ← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Central-binomial saving for any threshold cutoff. -/
theorem menu_saving (m R : ℕ) :
    menuWidth (m+1) R + 2^m ≤ 2^(2^(m+1)) := by
  let n := 2^(m+1)
  have hp : 2 * 2^(n-1) = 2^n := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ n from Nat.pow_pos (by decide))]
  have hu : (2^n - (m+1)).choose ((2^n - (m+1))/2) ≤ (2^(n-1)).centralBinom :=
    (Nat.choose_le_choose _ ((Nat.sub_le _ _).trans hp.ge)).trans (Nat.choose_le_centralBinom _ _)
  refine (Nat.add_le_add_right ((menu_binomial_upper (m+1) R).trans
    (Nat.clog_mono_right 2 hu)) _).trans ?_
  apply central_width (show 1 ≤ n from Nat.pow_pos (by decide))
  unfold n
  rw [Nat.pow_succ']

/-- The number of address bits saved from a raw N-bit table is between
half a truth table and 2054 truth tables, where N counts all functions. -/
theorem sharp_global {R : ℕ} (hm : 14 ≤ m) (hr : 2^(2^m)-m ≤ R) :
    2^(m-1) ≤ 2^(2^m) - menuWidth m R ∧ 2^(2^m) - menuWidth m R ≤ 2054 * 2^m := by
  have hu := global_log hm hr
  refine ⟨?_,by omega⟩
  cases m with
  | zero => omega
  | succ m =>
    have := menu_saving m R
    rw [Nat.add_sub_cancel]
    exact Nat.le_sub_of_add_le (by rwa [Nat.add_comm])

end QGCT.Catalog
