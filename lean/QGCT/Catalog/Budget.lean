module

public import QGCT.Catalog.Indicators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the height as a function of the gate budget

At level t the menu width is 8·4^t. We choose a width between r/64 and
r/16, leaving room for both subtrees and the final layer. The minterms
cost at most two menu widths, and their gate count times the binary
logarithm of the budget is at most twenty-four menu widths.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

theorem level_pow (t : ℕ) : level t = 2^(2*t+3) := by
  rw [level_eq, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]

theorem setup_estimates {t : ℕ} (h : 5 ≤ t) :
    2*t+9 ≤ 2^t ∧ (2*t+9)^2 ≤ 12*2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.pow_succ]
    constructor
    · omega
    nlinarith [ih.2]

theorem setup_small {t : ℕ} (h : 5 ≤ t) :
    setup t ≤ 2 * level t ∧ setup t * (2*t+9) ≤ 24 * level t := by
  obtain ⟨hl,hq⟩ := setup_estimates h
  rw [setup, level_eq, show 4^t = (2^t)^2 by rw [← Nat.pow_mul', Nat.pow_mul], Nat.pow_add]
  constructor
  · exact (Nat.mul_le_mul_left _ hl).trans (by ring_nf; exact le_rfl)
  rw [Nat.mul_assoc, ← Nat.pow_two]
  exact (Nat.mul_le_mul_left _ hq).trans (by ring_nf; exact le_rfl)

/-- This height works on every budget in the indicated range. -/
theorem choose_level (hl : 2^17 ≤ r) (hu : r ≤ 4^m) :
    ∃ t, 5 ≤ t ∧ t + 4 ≤ m ∧ 16 * level t ≤ r ∧ r ≤ 64 * level t := by
  let t := (Nat.log 2 r - 7) / 2
  have hlog : 17 ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide) hl
  have hml : Nat.log 2 r ≤ 2*m := by
    rw [show 4^m = 2^(2*m) from (Nat.pow_mul 2 2 m).symm] at hu
    exact (Nat.log_mono_right hu).trans (Nat.log_pow (by decide) _).le
  have ht : 7 + 2*t ≤ Nat.log 2 r ∧ Nat.log 2 r + 1 ≤ 9 + 2*t := by unfold t; omega
  refine ⟨t,by omega,by omega,?_,?_⟩
  · rw [level_pow,show 16 = 2^4 by decide, ← Nat.pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 + (2*t+3) ≤ Nat.log 2 r by omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  rw [level_pow, show 64 = 2^6 by decide, ← Nat.pow_add]
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) r).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem final_layer {t : ℕ} (ht : 5 ≤ t) (hl : 16 * level t ≤ r) (hu : r ≤ 64 * level t) :
    setup t + 4 * level t ≤ r ∧ 2*r ≤ (level t)^2 := by
  have hs := (setup_small ht).1
  have hg : 128 ≤ level t := by
    rw [level_pow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ 2*t+3 by omega)
  refine ⟨by omega, ?_⟩
  rw [Nat.pow_two]
  exact (show 2*r ≤ 128 * level t by omega).trans (Nat.mul_le_mul_right _ hg)

theorem setup_power {t : ℕ} (ht : 5 ≤ t) (hu : r ≤ 64 * level t) :
    r ^ setup t ≤ 2 ^ (24 * level t) := by
  have hr : r ≤ 2^(2*t+9) := by
    rw [level_pow, show 64 = 2^6 by decide, ← Nat.pow_add] at hu
    exact hu.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.pow_le_pow_left hr (setup t)).trans ?_
  rw [← Nat.pow_mul']
  exact Nat.pow_le_pow_right (by decide) (setup_small ht).2

end Palette

end QGCT.Catalog
