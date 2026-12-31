module

public import QGCT.Catalog.Orbit
public import QGCT.Catalog.Single
public import Mathlib.Data.Nat.Choose.Central

/-!
# Near-exact width when the number of gates is at most the arity

For `r ≤ m` the minimum binary width differs from
`log₂ ((m² + 2)^r) − log₂ (r^r)` by at most a linear term. The lower
bound uses all words of one-gate requests. The upper bound discounts the
factorial number of presentations of each maximal pool.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

theorem factorial_power (r : ℕ) : r ^ r ≤ r.factorial * 4 ^ r := by
  calc
    _ ≤ (r + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r + 1).ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
    _ = r.factorial * r.centralBinom := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.centralBinom,Nat.two_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.centralBinom_le_four_pow _)

theorem width_pow_le (m r : ℕ) :
    Fintype.card (Peak m r) * r ^ r ≤ (4 * letters m r) ^ r := by
  rcases le_total (m + r) (2 ^ (2 ^ m)) with h|h
  · have ht := Nat.mul_le_mul_left (Fintype.card (Peak m r)) (factorial_power r)
    rw [← Nat.mul_assoc] at ht
    rw [Nat.mul_pow, Nat.mul_comm (4 ^ r)]
    exact ht.trans (Nat.mul_le_mul_right _ (factorial_bound h))
  have hp : Fintype.card (Peak m r) ≤ 2 ^ width m r := Nat.le_pow_clog (by decide) _
  rw [width_zero h,Nat.pow_zero] at hp
  exact (Nat.mul_le_mul_right _ hp).trans (by
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_left (by unfold letters; omega) _)

theorem rounded_power {N : ℕ} (h : 0 < N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases (show 1 ≤ N from h).eq_or_lt with he|hl
  · rw [← he, Nat.clog_one_right]
    decide
  have hp := Nat.clog_pos (by decide : 1 < 2) hl
  have he := Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self 2 hl).le
  rwa [Nat.mul_comm 2 (2 ^ _), ← Nat.pow_succ, Nat.succ_pred_eq_of_pos hp] at he

theorem width_lower (m r : ℕ) :
    Nat.clog 2 ((m ^ 2 + 2) ^ r) ≤ width m r + Nat.clog 2 (r ^ r) := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact (single_lower m r).trans (Nat.mul_le_mul
    (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))

theorem width_upper {a b : ℕ} (h : 4 * letters m r ≤ 2 ^ b * a) :
    width m r + Nat.clog 2 (r ^ r) ≤ Nat.clog 2 (a ^ r) + b * r + 2 := by
  have hr : 0 < r ^ r := by
    cases r with
    | zero => decide
    | succ => exact Nat.pow_pos (Nat.succ_pos _)
  have hp : 0 < Fintype.card (Peak m r) := Fintype.card_pos_iff.mpr (peak_nonempty _ _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_add, Nat.pow_add _ (_ + _) 2, Nat.pow_add, Nat.pow_mul]
  refine (Nat.mul_le_mul (rounded_power hp) (rounded_power hr)).trans ?_
  rw [Nat.mul_mul_mul_comm 2 _ 2 _, Nat.mul_comm (2*2)]
  refine Nat.mul_le_mul_right _ ((width_pow_le m r).trans ?_)
  refine (Nat.pow_le_pow_left h r).trans ?_
  rw [Nat.mul_pow,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem width_general (m r : ℕ) :
    width m r + Nat.clog 2 (r ^ r) ≤ Nat.clog 2 (((m+r)^2 + 2) ^ r) + 4*r + 2 := by
  apply width_upper
  rw [Nat.pow_two (m + r)]
  have := Nat.le_mul_self (m + r)
  unfold letters
  omega

/-- An additive gap of at most six bits per gate and two rounding bits. -/
theorem width_interval (h : r ≤ m) :
    Nat.clog 2 ((m ^ 2 + 2) ^ r) ≤ width m r + Nat.clog 2 (r ^ r) ∧
    width m r + Nat.clog 2 (r ^ r) ≤ Nat.clog 2 ((m ^ 2 + 2) ^ r) + 6*r + 2 := by
  refine ⟨width_lower m r,width_upper ?_⟩
  have hs : m + r ≤ 2 * m := by omega
  have ht := Nat.mul_le_mul hs hs
  have := Nat.le_mul_self m
  rw [Nat.mul_mul_mul_comm 2 m 2 m] at ht
  rw [Nat.pow_two m]
  unfold letters
  omega

end QGCT.Catalog
