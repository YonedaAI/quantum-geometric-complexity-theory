module

public import QGCT.Swap.Lower

/-!
# Polynomial target sizes with a bounded additive degree loss
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open Filter PolynomialPanel

def factor (s : ℕ) := 240*s+1994

theorem estimate (hd : 1 ≤ d) : length d+1 ≤ d * factor d.size := by
  have hw : width d ≤ d.size + 2 := by
    rw [width,Nat.size_le,pow_add]
    have h : d < 2^d.size := Nat.size_le.mp le_rfl
    omega
  have hh : size d ≤ d.size + 7 := by unfold size;omega
  have he : 1 ≤ d := hd
  calc
    _ ≤ 9*d*(2*delta (d.size+7)+1) + 4*d*(3*delta (d.size+7)+1) + d := by
      unfold length block
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul (by omega) (by unfold delta;omega))
        (Nat.mul_le_mul_left _ (by unfold delta;omega))) he
    _ = _ := by unfold factor delta;ring

theorem dominates (a e : ℕ) : ∀ᶠ d : ℕ in atTop, a*(factor d.size)^e < d := by
  have hp : PolynomiallyBounded (fun s : ℕ => a*(factor s)^e*2) := by
    unfold factor
    fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with d hd hd'
  have hv := hu d.size (Nat.lt_size.mpr hd).le
  have hl : 2^d.size ≤ 2*d := by
    have he := Nat.size_le.mpr (show d < 2^d.size from Nat.size_le.mp le_rfl)
    have hb : 2^(d.size-1) ≤ d := Nat.lt_size.mp (by
      have : 0 < d.size := Nat.lt_size.mpr (by simpa)
      omega)
    rw [show d.size=d.size-1+1 by have : 0 < d.size := Nat.lt_size.mpr (by simpa);omega,
      pow_succ]
    omega
  omega

theorem plenty (a e : ℕ) :
    ∀ᶠ d : ℕ in atTop, a*(length d+1)^e < (ball d (e+1)).card := by
  filter_upwards [eventually_ge_atTop (2*e+1),
    dominates (a*(e+1).factorial*2^(e+1)) e] with d hd hh
  have h : a*(length d+1)^e * (e+1).factorial < (d+1-(e+1))^(e+1) := by
    let t := d+1-(e+1)
    calc
      _ ≤ a*(2*t*factor d.size)^e*(e+1).factorial := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          ((estimate (by omega : 1 ≤ d)).trans (Nat.mul_le_mul_right _ (by unfold t;omega))) e))
      _ = t^e*(a*(e+1).factorial*2^e*(factor d.size)^e) := by ring
      _ < t^(e+1) := by
        rw [pow_succ]
        have ht : 0 < t := by unfold t;omega
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        rw [pow_succ,← mul_assoc,mul_assoc _ 2,mul_comm 2,←mul_assoc] at hh
        unfold t
        omega
  have hx := Nat.pow_sub_le_descFactorial d (e+1)
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at hx
  exact (Nat.lt_of_mul_lt_mul_right (h.trans_le hx)).trans_le (choose_le_ball ..)
end QGCT.Swap
