module

public import QGCT.Masking.QueryCycleSignal

/-!
# Factorial growth at the logarithmic resolution scale

Whenever r reaches the n/log n scale, n is eventually at most r².
A sufficiently large constant multiple of r then has factorial
larger than 2ⁿ times the exponential cost of avoiding coincidences.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

variable {r : ℕ → ℕ} {n m c t d l : ℕ}

theorem square_large (hr : Scale r) : ∀ᶠ n in atTop, n ≤ r n ^ 2 := by
  obtain ⟨d,hd⟩ := (show PolynomiallyBounded (fun n => 2^(n/(r n+1))) from hr)
  obtain ⟨a,ha⟩ : PolynomiallyBounded (fun n => ((n+2)^2)^d) := by fun_prop
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ha.and (power_domination a))
  filter_upwards [hd,Noise.scale_large hr (b+1)] with n hn hm
  by_contra! he
  let q := n/(r n+1)
  have hq : n < (r n+1)*(q+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  have hu : r n ≤ q+1 := by
    by_contra! hu
    nlinarith only [hq,he,show q+1+1 ≤ r n from hu,Nat.zero_le q]
  have hh : n ≤ (q+2)^2 := hq.le.trans (by rw [sq]; exact Nat.mul_le_mul (Nat.succ_le_succ hu) (Nat.le_succ _))
  exact (hb q (by omega)).2.not_ge ((hn.trans (Nat.pow_le_pow_left hh d)).trans (hb q (by omega)).1)

theorem factorial_room (h : n ≤ m^2)
    (he : Resolves n (n^d) m) (h₁ : 2*(4*d+1)*m ≤ l)
    (h₂ : l ≤ c*m) (h₃ : 2^c ≤ m) : 2^(n+l) ≤ l.factorial := by
  have ht : 2^n ≤ m^(4*d*m) := by
    apply ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans he).trans
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left h d) (2*m)).trans
    rw [← pow_mul,← pow_mul,show 2*(d*(2*m)) = 4*d*m by ring]
  have hu : 2^l ≤ m^m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left h₃ _
  let M := (4*d+1)*m
  have hm : m ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hl : M+M ≤ l := by unfold M; rwa [← two_mul,← mul_assoc]
  rw [pow_add]
  apply (Nat.mul_le_mul ht hu).trans
  rw [← pow_add,show 4*d*m+m = M by unfold M; ring]
  apply (Nat.pow_le_pow_left (hm.trans (Nat.le_succ _)) M).trans
  apply (Nat.le_mul_of_pos_left _ (Nat.factorial_pos M)).trans
  exact Nat.factorial_mul_pow_le_factorial.trans (Nat.factorial_le hl)

theorem enough_factorials (hr : Scale r) (hp : PolynomiallyBounded r) (hc : 0 < c) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ n in atTop, ∃ l,
      c*(s*r n) = l+1 ∧ 2*l ≤ 2^n ∧ 2^(n+l) ≤ l.factorial := by
  obtain ⟨d,hd⟩ := hr.resolves_even
  let s := 4*(4*d+1)
  have hs : 0 < s := by unfold s; omega
  obtain ⟨a,ha⟩ : PolynomiallyBounded (fun n => 2*(c*(s*r n))) := by fun_prop
  refine ⟨s,hs,?_⟩
  filter_upwards [hd,ha,power_domination a,square_large hr,Noise.scale_large hr (2^(c*s))]
    with n he hn hN hsq hR
  have hv := he.pos
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : c*(s*r n) ≠ 0)
  refine ⟨l,hl,?_,factorial_room hsq he ?_ ?_ hR⟩
  · omega
  · have hh := Nat.le_mul_of_pos_left (s*r n) hc
    have hu : s*r n = 2*(2*(4*d+1)*r n) := by unfold s; ring
    omega
  rw [mul_assoc,hl]
  exact Nat.le_succ _

end Coherent.Cycles

end QGCT.Masking
