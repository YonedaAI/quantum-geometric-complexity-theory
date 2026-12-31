module

public import QGCT.Catalog.Reduced
public import QGCT.Catalog.Scale

/-!
# Factorial savings for the executable syntax catalog

The last allowed length dominates the sum of the upper bounds for every
shorter length. Consequently handling all smaller budgets at once costs
at most a factor of two in the resulting capacity bound.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Reduced

theorem letters_mono (m : ℕ) : Monotone (letters m) := by
  intro a b h
  have hs := Nat.add_le_add_left h m
  have := Nat.mul_le_mul hs hs
  unfold letters
  omega

theorem capacity_factorial (m r : ℕ) :
    capacity m r * r.factorial ≤ 2 * letters m r ^ r := by
  induction r with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact (count_bound m 0).trans (by simp)
  | succ r ih =>
    rw [capacity,Nat.add_mul, Nat.two_mul (letters m (r+1) ^ (r+1))]
    refine Nat.add_le_add ?_ (count_bound m (r+1))
    rw [Nat.factorial_succ, Nat.mul_comm (r+1), ← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (letters_mono m (Nat.le_succ _)) _)
      (by unfold letters; have := Nat.le_mul_self (m+(r+1)); omega)

theorem capacity_power (m r : ℕ) :
    capacity m r * r^r ≤ 2 * (4 * letters m r)^r := by
  have hu := Nat.mul_le_mul_left (capacity m r) (factorial_power r)
  rw [← Nat.mul_assoc] at hu
  rw [Nat.mul_pow, Nat.mul_comm (4 ^ r), ← Nat.mul_assoc]
  exact hu.trans (Nat.mul_le_mul_right _ (capacity_factorial m r))

theorem bits_upper {a b : ℕ} (h : 4 * letters m r ≤ 2^b * a) :
    bits m r + Nat.clog 2 (r ^ r) ≤ Nat.clog 2 (a ^ r) + b * r + 3 := by
  have hr : 0 < r ^ r := by
    cases r with
    | zero => decide
    | succ => exact Nat.pow_pos (Nat.succ_pos _)
  have hc : 0 < capacity m r := by
    obtain ⟨i,_⟩ := representative_exists (inputs (U := Bool) m)
    have hz : poolCost (inputs m) = 0 := (optimalPrice m).free
    obtain ⟨j,_⟩ := unrank_complete (r := r) (hz.le.trans (Nat.zero_le _)) i
    exact Nat.zero_lt_of_lt j.isLt
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_add, Nat.pow_add _ (_ + _) 3, Nat.pow_add, Nat.pow_mul]
  refine (Nat.mul_le_mul (rounded_power hc) (rounded_power hr)).trans ?_
  rw [Nat.mul_mul_mul_comm 2 _ 2 _, Nat.mul_comm (2*2)]
  refine (Nat.mul_le_mul_right _ (capacity_power m r)).trans ?_
  rw [Nat.mul_comm 2 ((4 * letters m r) ^ r), Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.pow_le_pow_left h r).trans ?_
  rw [Nat.mul_pow, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem small_budget (h : r ≤ m) :
    bits m r + Nat.clog 2 (r ^ r) ≤ Nat.clog 2 ((m^2+2)^r) + 6*r + 3 := by
  apply bits_upper
  have hs : m + r ≤ 2 * m := by omega
  have ht := Nat.mul_le_mul hs hs
  have := Nat.le_mul_self m
  rw [Nat.mul_mul_mul_comm 2 m 2 m] at ht
  rw [Nat.pow_two m]
  unfold letters
  omega

theorem large_budget (hm : m ≤ r) :
    bits m r ≤ Nat.clog 2 (r^r) + 6*r + 1 := by
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r
    exact ((bits_reduced m 0).trans (bits_poly m 0)).trans (by simp)
  apply Nat.clog_le_of_le_pow
  have ht : 4 * letters m r ≤ 2^6 * (r * r) := by
    have hw : m + r ≤ 2 * r := by omega
    have hc := Nat.mul_le_mul hw hw
    rw [Nat.mul_mul_mul_comm 2 r 2 r] at hc
    have := Nat.le_mul_self r
    unfold letters
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r^r from Nat.pow_pos h)
  refine (capacity_power m r).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht r)).trans ?_)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ, Nat.pow_add,
    Nat.mul_comm 2 (2^(6*r) * _), Nat.mul_right_comm _ 2]
  rw [← Nat.mul_assoc, Nat.mul_comm (2^(6*r))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_pow_clog (by decide) _)))

end Reduced

end QGCT.Catalog
