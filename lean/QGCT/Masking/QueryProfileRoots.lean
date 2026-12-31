module

public import QGCT.Masking.QueryProfilePlace
public import Mathlib.Data.Nat.Sqrt

/-!
# Exact square-root budget and order tradeoff

A gate or price allowance of 2^O(√n) requires order Ω(√n) once
precision is adequate. In particular a fourth-root order is too small.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

def rootBudget (n : ℕ) := 2^(Nat.sqrt n + 1)

theorem root_base : Base rootBudget := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (power_domination 2)
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  have hu := Nat.le_sqrt.mpr hn
  exact (Nat.lt_succ_sqrt' n).le.trans (hk _ (hu.trans (Nat.le_succ _))).le

theorem short_of_bound (h : ∀ d, ∀ᶠ n in atTop, d * D n ≤ n) : Short D := by
  apply isLittleO_iff.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hp : 1 ≤ ε*k := by rw [mul_comm,← div_le_iff₀ he]; exact hk.le
  filter_upwards [h k] with n hn
  rw [Real.norm_natCast,Real.norm_natCast]
  have hu : (k:ℝ)*D n ≤ n := by exact_mod_cast hn
  exact (le_mul_of_one_le_left (by positivity) hp).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hu he.le))

theorem root_short : Short Nat.sqrt := by
  apply short_of_bound
  intro d
  filter_upwards [eventually_ge_atTop (d*d)] with n hn
  exact (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hn)).trans (Nat.sqrt_le _)

theorem root_below : BelowFull rootBudget := by
  rintro ⟨d,hd⟩
  obtain ⟨n,hn,hk⟩ := (hd.and (eventually_ge_atTop ((2*d+1)*(2*d+1)))).exists
  have hu := Nat.le_sqrt.mpr hk
  rw [rootBudget,← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hn
  nlinarith [Nat.sqrt_le n]

theorem root_coverage : Coverage rootBudget D ↔
    ∃ d : ℕ, ∀ᶠ n in atTop, Nat.sqrt n ≤ d*(D n+1) := by
  simp only [Coverage,rootBudget,Nat.log_pow (by decide : 1<2)]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨2*d,?_⟩
    filter_upwards [hd,eventually_ge_atTop 1] with n hn hh
    have hp := Nat.sqrt_pos.mpr hh
    apply Nat.le_of_mul_le_mul_left _ hp
    apply ((Nat.sqrt_le n).trans hn).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d
      (show Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n by omega))).trans
    exact le_of_eq (by ring)
  rintro ⟨d,hd⟩
  refine ⟨d+1,?_⟩
  filter_upwards [hd] with n hn
  have hh : Nat.sqrt n+1 ≤ (d+1)*(D n+1) := by rw [Nat.add_mul]; omega
  apply (Nat.lt_succ_sqrt n).le.trans
  apply (Nat.mul_le_mul_right _ hh).trans
  exact le_of_eq (by rw [Nat.succ_eq_add_one]; ring)

theorem root_enough : Coverage rootBudget Nat.sqrt :=
  root_coverage.mpr ⟨1,Eventually.of_forall fun n => by omega⟩

def fourth (n : ℕ) := Nat.sqrt (Nat.sqrt n)

theorem fourth_short : Short fourth := by
  apply short_of_bound
  intro d
  filter_upwards [Mixed.sublinear root_short d] with n hn
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)).trans hn

theorem fourth_fails : ¬ Coverage rootBudget fourth := by
  intro h
  obtain ⟨d,hd⟩ := root_coverage.mp h
  let k := 2*d+1
  obtain ⟨n,hn,hk⟩ := (hd.and (eventually_ge_atTop ((k*k)*(k*k)))).exists
  have hu : 2*d+1 ≤ fourth n := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hk)
  have hh : fourth n*fourth n ≤ Nat.sqrt n := Nat.sqrt_le _
  nlinarith

end Coherent.Quotients.Fusion

end QGCT.Masking
