module

public import QGCT.Boundary.Greedy

/-!
# Exponential size of any sound family of gate cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Boundary

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Coverage

variable {n : ℕ} {ι : Type*}

variable [Fintype ι] {A : ι → Pool n} {I : Finset ι} {f : Fn n} {s : ℕ}

omit [Fintype ι] in
theorem nonempty (h : Lower A I s) (hs : 0 < s) : 0 < I.card := by
  by_contra! he
  have := h ∅ (by simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero he)])
  simp at this
  omega

/-- Finish by choosing at least one new cut per rule. -/
theorem direct (hc : ∀ i, Cut {f} (A i)) (h : Lower A I s) : s ≤ I.card := by
  induction s generalizing I with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have hi := nonempty h (by omega)
    obtain ⟨r,hr⟩ := shrink hc hi
    have ht := ih (I := left A I r) (after_rule h r)
    have hp : (scale n - 1) * I.card < scale n * I.card :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (positive n) (by decide)) hi
    have := Nat.lt_of_mul_lt_mul_left (hr.trans_lt hp)
    omega

/-- Even an optimally chosen family must keep an exponential number
of distinct columns once the certified bound exceeds linear size. -/
theorem mass (hc : ∀ i, Cut {f} (A i)) (h : Lower A I s) (k : ℕ) :
    scale n ^ k * (s - k) ≤ (scale n - 1) ^ k * I.card := by
  induction k generalizing s I with
  | zero => simpa using direct hc h
  | succ k ih =>
    by_cases hs : 0 < s
    · obtain ⟨r,hr⟩ := shrink hc (nonempty h hs)
      have step := ih (after_rule h r)
      rw [Nat.sub_sub, add_comm 1 k] at step
      calc
        _ = scale n * (scale n ^ k * (s - (k+1))) := by rw [pow_succ', mul_assoc]
        _ ≤ scale n * ((scale n - 1) ^ k * (left A I r).card) := Nat.mul_le_mul_left _ step
        _ = (scale n - 1) ^ k * (scale n * (left A I r).card) := mul_left_comm _ _ _
        _ ≤ (scale n - 1) ^ k * ((scale n - 1) * I.card) := Nat.mul_le_mul_left _ hr
        _ = _ := by rw [pow_succ, mul_assoc]
    · simp [show s = 0 by omega]

lemma bernoulli (a k : ℕ) : a^k * (a + k) ≤ (a+1)^k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (a+1) * (a^k * (a+k)) := by
        rw [pow_succ, mul_assoc, mul_left_comm (a+1)]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (a+1) * ((a+1)^k * a) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ', mul_assoc]

lemma twice (n : ℕ) : (scale n - 1)^(scale n - 1) * 2 ≤ scale n^(scale n - 1) := by
  let a := scale n - 1
  have h := bernoulli a a
  have ha : 0 < a := by unfold a scale; omega
  have eq : scale n = a + 1 := by unfold a scale; omega
  change a^a * 2 ≤ scale n^a
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ ha
  simpa only [mul_assoc, two_mul] using h

theorem exponential (hc : ∀ i, Cut {f} (A i)) (h : Lower A I s) (k : ℕ) :
    2^k * (s - (scale n - 1) * k) ≤ I.card := by
  let a := scale n - 1
  have ha : 0 < a := by unfold a scale; omega
  have hpow : a^(a*k) * 2^k ≤ scale n^(a*k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (twice n) k
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ha (a*k))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right (s - a*k) hpow).trans (mass hc h _)

theorem polynomial_cap (hc : ∀ i, Cut {f} (A i)) (h : Lower A I s)
    {k : ℕ} (size : I.card < 2^k) : s ≤ (scale n - 1) * k := by
  by_contra! hh
  have small := (exponential hc h k).trans_lt size
  exact small.not_ge (Nat.le_mul_of_pos_right _ (by omega))
end QGCT.Boundary
