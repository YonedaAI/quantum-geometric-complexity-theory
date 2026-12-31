module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Order of error under De Morgan gates

A polynomial has a positive initial term if, after factoring out its first
power of the indeterminate, its new constant term is the image of a positive
integer. This records absence of cancellation without ordering the coefficient
ring. In particular it works over the complex numbers.

For a pair of inputs at which a wire evaluates to different bits, record
upper bounds `2^a` and `2^b` for the two orders of error. A binary gate
increases the budget `a+b` by at most one, and negation preserves it.
-/

@[expose] public section

namespace QGCT.BooleanSemantics

open Polynomial

variable {R : Type*} [CommRing R] {p q u v : R[X]} {d e a b s t k : ℕ}

/-- The coefficient at order `d` is a positive integer and all earlier
coefficients vanish. In positive characteristic the integer may map to zero. -/
def PositiveTerm (p : R[X]) (d : ℕ) : Prop :=
  ∃ q : R[X], ∃ n : ℕ, 0 < n ∧ p = X ^ d * q ∧ constantCoeff q = n

theorem PositiveTerm.order_le [CharZero R] (h : PositiveTerm p d) (hk : X ^ k ∣ p) :
    k ≤ d := by
  obtain ⟨q, n, hn, rfl, hq⟩ := h
  by_contra! hlt
  have he := X_pow_dvd_iff.mp hk (0 + d) (by omega)
  rw [coeff_X_pow_mul] at he
  exact (Nat.cast_ne_zero.mpr hn.ne' : (n : R) ≠ 0) (hq.symm.trans he)

theorem PositiveTerm.of_constant_one (hp : constantCoeff p = 1) : PositiveTerm p 0 :=
  ⟨p, 1, by decide, by simp, by simpa using hp⟩

theorem PositiveTerm.mul (hp : PositiveTerm p d) (hq : PositiveTerm q e) :
    PositiveTerm (p * q) (d + e) := by
  obtain ⟨p', i, hi, rfl, hpi⟩ := hp
  obtain ⟨q', j, hj, rfl, hqj⟩ := hq
  exact ⟨p' * q', i * j, Nat.mul_pos hi hj, by rw [pow_add]; ring,
    by rw [map_mul, hpi, hqj, Nat.cast_mul]⟩

private theorem add_positive_term (hp : PositiveTerm p d) (hq : PositiveTerm q e) (h : d ≤ e) :
    PositiveTerm (p + q) d := by
  obtain ⟨p', i, hi, rfl, hpi⟩ := hp
  obtain ⟨q', j, hj, rfl, hqj⟩ := hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  cases r with
  | zero =>
    exact ⟨p' + q', i + j, by omega, by simp [mul_add],
      by rw [map_add, hpi, hqj, Nat.cast_add]⟩
  | succ r =>
    refine ⟨p' + X ^ (r + 1) * q', i, hi, by rw [pow_add]; ring, ?_⟩
    rw [map_add, hpi, map_mul, map_pow, show constantCoeff (X : R[X]) = 0 by simp]
    simp

theorem PositiveTerm.add (hp : PositiveTerm p d) (hq : PositiveTerm q e) :
    PositiveTerm (p + q) (min d e) := by
  rcases le_total d e with h | h
  · rw [min_eq_left h]
    exact add_positive_term hp hq h
  · rw [min_eq_right h, add_comm]
    exact add_positive_term hq hp h

/-- Zero, or a polynomial with positive initial term. -/
def NonnegativeInitial (p : R[X]) : Prop := p = 0 ∨ ∃ d, PositiveTerm p d

theorem NonnegativeInitial.add (hp : NonnegativeInitial p) (hq : NonnegativeInitial q) :
    NonnegativeInitial (p + q) := by
  rcases hp with rfl | ⟨_, hp⟩
  · simpa using hq
  rcases hq with rfl | ⟨_, hq⟩
  · rw [add_zero]
    exact .inr ⟨_, hp⟩
  exact .inr ⟨_, hp.add hq⟩

theorem NonnegativeInitial.mul (hp : NonnegativeInitial p) (hq : NonnegativeInitial q) :
    NonnegativeInitial (p * q) := by
  rcases hp with rfl | ⟨_, hp⟩
  · exact .inl (zero_mul _)
  rcases hq with rfl | ⟨_, hq⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨_, hp.mul hq⟩

/-- Both a wire and its complement have nonnegative initial term. -/
structure BitExpansion (p : R[X]) : Prop where
  bit : constantCoeff p = 0 ∨ constantCoeff p = 1
  pos : NonnegativeInitial p
  neg : NonnegativeInitial (1 - p)

theorem BitExpansion.compl (hp : BitExpansion p) : BitExpansion (1 - p) := by
  refine ⟨?_, hp.neg, by rw [sub_sub_cancel]; exact hp.pos⟩
  rcases hp.bit with h | h <;> rw [map_sub, map_one, h] <;> simp

theorem BitExpansion.mul (hp : BitExpansion p) (hq : BitExpansion q) :
    BitExpansion (p * q) := by
  refine ⟨?_, hp.pos.mul hq.pos, ?_⟩
  · rw [map_mul]
    rcases hp.bit with h | h <;> rw [h]
    · exact .inl (zero_mul _)
    simpa only [one_mul] using hq.bit
  · rw [show 1 - p * q = (1 - p) + p * (1 - q) by ring]
    exact hp.neg.add (hp.pos.mul hq.neg)

/-- An error of order at most `2^a`. -/
def ErrorBound (p : R[X]) (a : ℕ) : Prop := ∃ d ≤ 2 ^ a, PositiveTerm p d

theorem ErrorBound.clog_le [CharZero R] (h : ErrorBound p a) (hk : X ^ k ∣ p) :
    Nat.clog 2 k ≤ a := by
  obtain ⟨_, hd, hp⟩ := h
  exact Nat.clog_le_of_le_pow ((hp.order_le hk).trans hd)

theorem ErrorBound.mul (hp : ErrorBound p a) (hq : ErrorBound q b) (h : b ≤ a) :
    ErrorBound (p * q) (a + 1) := by
  obtain ⟨d, hd, hd'⟩ := hp
  obtain ⟨e, he, he'⟩ := hq
  have := he.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  exact ⟨_, by rw [pow_succ]; omega, hd'.mul he'⟩

theorem ErrorBound.compl_mul (hp : ErrorBound (1 - p) a)
    (h₁ : BitExpansion p) (h₂ : BitExpansion q) : ErrorBound (1 - p * q) a := by
  rw [show 1 - p * q = (1 - p) + p * (1 - q) by ring]
  rcases h₁.pos.mul h₂.neg with he | ⟨d, hd⟩
  · simpa only [he, add_zero] using hp
  obtain ⟨e, he, he'⟩ := hp
  exact ⟨_, (min_le_left _ _).trans he, he'.add hd⟩

/-- Joint error bounds at a false input and a true input. -/
def JointBound (p q : R[X]) (s : ℕ) : Prop :=
  ∃ a b, a + b ≤ s ∧ ErrorBound p a ∧ ErrorBound (1 - q) b

theorem JointBound.mono (h : JointBound p q s) (hst : s ≤ t) : JointBound p q t := by
  obtain ⟨a, b, hab, hp, hq⟩ := h
  exact ⟨a, b, hab.trans hst, hp, hq⟩

theorem JointBound.mul (h₁ : JointBound p q s) (h₂ : JointBound u v s)
    (hq : BitExpansion q) (hv : BitExpansion v) : JointBound (p * u) (q * v) (s + 1) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h₁
  obtain ⟨c, d, hcd, hc, hd⟩ := h₂
  rcases le_total c a with h | h
  · exact ⟨a + 1, b, by omega, ha.mul hc h, hb.compl_mul hq hv⟩
  rw [mul_comm p u, mul_comm q v]
  exact ⟨c + 1, d, by omega, hc.mul ha h, hd.compl_mul hv hq⟩

theorem JointBound.mul_one (h : JointBound p q s) (hu : constantCoeff u = 1)
    (hq : BitExpansion q) (hv : BitExpansion v) : JointBound (p * u) (q * v) (s + 1) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have hu' : ErrorBound u 0 := ⟨0, Nat.zero_le _, PositiveTerm.of_constant_one hu⟩
  exact ⟨a + 1, b, by omega, ha.mul hu' (Nat.zero_le _), hb.compl_mul hq hv⟩

/-- A two-point invariant for a wire of binary depth `s`. -/
structure PairExpansion (p q : R[X]) (s : ℕ) : Prop where
  left : BitExpansion p
  right : BitExpansion q
  forward : constantCoeff p = 0 → constantCoeff q = 1 → JointBound p q s
  backward : constantCoeff q = 0 → constantCoeff p = 1 → JointBound q p s

theorem PairExpansion.symm (h : PairExpansion p q s) : PairExpansion q p s :=
  ⟨h.right, h.left, h.backward, h.forward⟩

theorem PairExpansion.compl (h : PairExpansion p q s) :
    PairExpansion (1 - p) (1 - q) s := by
  have step {u v : R[X]} (huv : PairExpansion u v s)
      (h₀ : constantCoeff (1 - u) = 0) (h₁ : constantCoeff (1 - v) = 1) :
      JointBound (1 - u) (1 - v) s := by
    rw [map_sub, map_one, sub_eq_zero] at h₀
    rw [map_sub, map_one, sub_eq_self] at h₁
    obtain ⟨a, b, hab, ha, hb⟩ := huv.backward h₁ h₀.symm
    exact ⟨b, a, by omega, hb, by rw [sub_sub_cancel]; exact ha⟩
  exact ⟨h.left.compl, h.right.compl, step h, step h.symm⟩

variable [Nontrivial R]

private theorem mul_forward (h₁ : PairExpansion p q s) (h₂ : PairExpansion u v t)
    (h₀ : constantCoeff (p * u) = 0) (h₁' : constantCoeff (q * v) = 1) :
    JointBound (p * u) (q * v) (max s t + 1) := by
  rw [map_mul] at h₀ h₁'
  have hq : constantCoeff q = 1 :=
    h₁.right.bit.resolve_left fun he => zero_ne_one (by simpa only [he, zero_mul] using h₁')
  have hv : constantCoeff v = 1 :=
    h₂.right.bit.resolve_left fun he => zero_ne_one (by simpa only [he, mul_zero] using h₁')
  rcases h₁.left.bit with hp | hp
  · have h := (h₁.forward hp hq).mono (le_max_left s t)
    rcases h₂.left.bit with hu | hu
    · exact h.mul ((h₂.forward hu hv).mono (le_max_right s t)) h₁.right h₂.right
    exact h.mul_one hu h₁.right h₂.right
  rw [hp, one_mul] at h₀
  rw [mul_comm p u, mul_comm q v]
  exact ((h₂.forward h₀ hv).mono (le_max_right s t)).mul_one hp h₂.right h₁.right

theorem PairExpansion.mul (h₁ : PairExpansion p q s) (h₂ : PairExpansion u v t) :
    PairExpansion (p * u) (q * v) (max s t + 1) :=
  ⟨h₁.left.mul h₂.left, h₁.right.mul h₂.right, mul_forward h₁ h₂,
    mul_forward h₁.symm h₂.symm⟩

end QGCT.BooleanSemantics
