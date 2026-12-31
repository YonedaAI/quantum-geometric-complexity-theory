module

public import QGCT.Gap.CutSegment

/-!
# Integral premium for adaptive exposure

A true answer consumes one unit of allowance. The premium
rounds up independently at each branch. An odd last copy
makes an exact additional contribution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

variable {N d t : ℕ}

def boost (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, t+1 => (boost N n (t+1) + boost N n t + N + 1)/2

@[simp] theorem boost_empty (N t : ℕ) : boost N 0 t = 0 := rfl

@[simp] theorem boost_exhausted (N n : ℕ) : boost N n 0 = 0 := by cases n <;> rfl

theorem boost_saturated (N : ℕ) (h : n ≤ t) : boost N n t = n*((N+1)/2) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t
    · omega
    rw [boost,ih (by omega),ih (by omega),Nat.succ_mul]
    omega

theorem boost_odd (d n t : ℕ) : boost (2*d+1) n t = boost (2*d) n t + min n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      by_cases h : n ≤ t
      · have hh := Nat.succ_le_succ h
        rw [boost_saturated _ hh,boost_saturated _ hh,min_eq_left hh,
          show (2*d+1+1)/2 = (2*d+1)/2+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [boost,boost,ih,ih]
      omega

theorem boost_split (N n t : ℕ) :
    boost N n t = boost (2*(N/2)) n t + (N%2)*min n t := by
  rcases Nat.mod_two_eq_zero_or_one N with he|he
  · rw [he,zero_mul,add_zero,show 2*(N/2) = N by omega]
  rw [he,one_mul,← boost_odd,show 2*(N/2)+1 = N by omega]

@[simp] theorem boost_zero (n t : ℕ) : boost 0 n t = 0 := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => cases t <;> simp [boost,ih]

theorem boost_two (n t : ℕ) : boost 2 n t = min n (2*t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t
    · simp
    rw [boost,ih,ih]
    omega

theorem boost_le (N n t : ℕ) :
    boost N n t ≤ (N/2)*min n (2*t) + (N%2)*min n t := by
  rw [boost_split]
  apply Nat.add_le_add_right
  generalize N/2 = d
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [boost]
      have ha := ih (t+1)
      have hb := ih t
      have hh := Nat.mul_le_mul_left d
        (show min n (2*(t+1)) + min n (2*t) + 2 ≤ 2*min (n+1) (2*(t+1)) by omega)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm d 2,Nat.mul_comm d 2] at hh
      omega

theorem boost_premium (N n t : ℕ) : (N:ℝ)*premium n t ≤ boost N n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simpa using (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
        (premium_exhausted (n+1)))
    | succ t =>
      have hh : (boost N n (t+1):ℝ)+boost N n t+N ≤ 2*(boost N (n+1) (t+1):ℝ) := by
        exact_mod_cast (show boost N n (t+1)+boost N n t+N ≤ 2*boost N (n+1) (t+1) by
          rw [boost]; omega)
      linarith only [hh,ih (t+1),ih t,mul_le_mul_of_nonneg_left (premium_step n t)
        (Nat.cast_nonneg N)]

theorem boost_lower (N n t : ℕ) :
    (↑(2*(N/2):ℕ):ℝ)*premium n t + (N%2:ℕ)*(min n t:ℕ) ≤ (boost N n t:ℝ) := by
  rw [boost_split,Nat.cast_add,Nat.cast_mul (N%2)]
  exact add_le_add_left (boost_premium _ _ _) _

end QGCT.Gap.Slices.Cut.Cover
