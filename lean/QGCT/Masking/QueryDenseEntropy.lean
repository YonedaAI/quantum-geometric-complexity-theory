module

public import QGCT.Masking.QueryDensePanel
public import QGCT.Masking.QueryDenseGrowth

/-!
# Exponential lower bounds stable under further edits

On an edit sphere of radius floor(aⁿ), take any p with 1 < p and
p² < a. The overwhelming majority exceeds pⁿ price and (p²)ⁿ gate
size even after translations, complementation and floor((p²)ⁿ)
additional arbitrary edits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise Filter
open scoped Classical

namespace Coherent.Dense

variable {n s p : ℕ} {a u : ℝ}

def capacity (n s : ℕ) := 1000*(n+1)*(s+1)

theorem cap (hs : s ≤ 2^n) (hp : p^2 ≤ s) :
    circuitBits n s ≤ capacity n s ∧ classExponent n p ≤ capacity n s := by
  have hn : n < 2^n := Nat.lt_two_pow_self
  have hl : p ≤ s := (Nat.le_self_pow (by decide) p).trans hp
  constructor
  · have he : Nat.clog 2 (n+s+1) ≤ n+1 :=
      Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
    unfold circuitBits capacity
    dsimp only
    nlinarith only [he,Nat.mul_le_mul_right s he,Nat.zero_le n,Nat.zero_le s,Nat.zero_le (n*s)]
  have he : Nat.log 2 (4*(p+1)+n) ≤ n+4 := by
    apply (Nat.log_le_clog ..).trans
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  have hh : (4*(p+1))^2 ≤ 48*(s+1) := by nlinarith only [hp,hl]
  unfold classExponent capacity
  apply (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_right 2 he) _) hh) _).trans
  nlinarith only [Nat.zero_le n,Nat.zero_le s,Nat.zero_le (n*s)]

def lower (u : ℝ) (n : ℕ) := ⌊(u^2)^n⌋₊

theorem capacity_bound (hu : 1 < u) (he : u^2 < a) :
    ∀ᶠ n in atTop, n+1+(capacity n (lower u n)+1)+(n+1)*lower u n < ⌊a^n⌋₊ := by
  have h := growth (D := fun n => 3000*(n+1)) (by fun_prop)
    (by positivity : 0 < u^2) he
  filter_upwards [h] with n hn
  apply Nat.le_floor
  unfold capacity lower
  push_cast at hn ⊢
  have hp : 1 ≤ (u^2)^n := one_le_pow₀ (one_le_pow₀ hu.le)
  have hl := Nat.floor_le (by positivity : 0 ≤ (u^2)^n)
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hn,hp,hl,hm,hh,Nat.cast_nonneg (α := ℝ) n]

def Strong (f : BooleanFunction n) (u : ℝ) :=
  HardBall f (lower u n) ⌊u^n⌋₊ (lower u n)

theorem Strong.cost {f v : BooleanFunction n} (hu : 0 < u) (hf : Strong f u)
    {x : BitString n} {b : Bool} (hv : edits (Variant f x b) v ≤ lower u n) :
    (u^2)^n < (size v:ℝ) ∧ u^n < maximumPrice {v} + 1 := by
  obtain ⟨hs,hp⟩ := hf x b v hv
  exact ⟨(Nat.floor_lt (by positivity)).mp hs,
    (Nat.lt_floor_add_one _).trans (by linarith only [hp])⟩

theorem Strong.self {f : BooleanFunction n} (hu : 0 < u) (hf : Strong f u) :
    (u^2)^n < (size f:ℝ) ∧ u^n < maximumPrice {f} + 1 := by
  apply hf.cost hu (x := origin n) (b := false)
  simp [edits,Variant]

theorem cap_lower (hu : 1 < u) (he : u^2 < 2) (n : ℕ) :
    circuitBits n (lower u n) ≤ capacity n (lower u n) ∧
    classExponent n ⌊u^n⌋₊ ≤ capacity n (lower u n) := by
  apply cap
  · exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (u^2)^n)).trans
      (pow_le_pow_left₀ (by positivity) he.le n)
  apply Nat.le_floor
  rw [Nat.cast_pow,swapped]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _

end Coherent.Dense

end QGCT.Masking
