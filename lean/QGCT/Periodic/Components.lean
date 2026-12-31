module

public import QGCT.Periodic.Totient

/-!
# Integer cycle coefficients from primitive characters

The coefficient below counts dimensions with sign. A whole cycle
contributes its length at exactly the degrees divisible by it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset ArithmeticFunction

def part (q k : ℕ) : ℤ := if k ∣ q then moebius (q / k) * k else 0

theorem part_bounds (q k : ℕ) : -(k : ℤ) ≤ part q k ∧ part q k ≤ (k : ℤ) := by
  rw [← abs_le,part]
  split_ifs
  · rw [abs_mul,Int.abs_natCast]
    simpa using mul_le_mul_of_nonneg_right (abs_moebius_le_one (n := q/k))
      (Int.natCast_nonneg k)
  · simp

theorem parts {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    primitive q d = ∑ k ∈ d.divisors, part q k := by
  have he : q.divisors.filter (fun k => k ∣ d) = d.divisors.filter (fun k => k ∣ q) := by
    ext
    simp [Nat.mem_divisors,hq.ne',hd.ne',and_comm]
  unfold primitive part block
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,← sum_filter,he]

def extent (q L : ℕ) : ℤ := ∑ i ∈ range L, part q (i+1)

theorem extent_bound (q L : ℕ) : extent q L ≤ ∑ i ∈ range L, ((i+1 : ℕ) : ℤ) :=
  sum_le_sum fun i _ => (part_bounds q (i+1)).2

theorem primitive_small {q : ℕ} (hq : 0 < q) :
    -5 * primitive q 1 + 2 * primitive q 3 + 3 * primitive q 4 + 3 * primitive q 5 ≤ 42 := by
  rw [parts hq (by decide : 0 < 1),parts hq (by decide : 0 < 3),
    parts hq (by decide : 0 < 4),parts hq (by decide : 0 < 5),
    show Nat.divisors 1 = {1} by decide +kernel,
    show Nat.divisors 3 = {1,3} by decide +kernel,
    show Nat.divisors 4 = {1,2,4} by decide +kernel,
    show Nat.divisors 5 = {1,5} by decide +kernel]
  simp
  have h₁ := (part_bounds q 1).2
  have h₂ := (part_bounds q 2).2
  have h₃ := (part_bounds q 3).2
  have h₄ := (part_bounds q 4).2
  have h₅ := (part_bounds q 5).2
  omega

end QGCT.Periodic
