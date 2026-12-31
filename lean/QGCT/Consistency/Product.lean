module

public import QGCT.Consistency.Mixed

/-!
# A uniform scale for disjoint prefixes and the query tradeoff

Spend at most a 1/2590 fraction of the length on verification
tags. The remaining circuit bound still has half the established
strict gain over twice the entire original input length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


open Filter

def amount (n : ℕ) := n/(20720*(n.size+5))

def target (n : ℕ) := 2*n+n/1294-310

theorem spent (n : ℕ) : 2590*extent (amount n) ≤ n := by
  have hs : (amount n).size ≤ n.size := Nat.size_le.mpr
    ((Nat.div_le_self _ _).trans_lt (Nat.size_le.mp le_rfl))
  calc
    _ = amount n*(2590*(8*(amount n).size+35)) := by unfold extent; ring
    _ ≤ amount n*(20720*(n.size+5)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem margin (n : ℕ) : target n ≤ floor (n-extent (amount n)) := by
  have := spent n
  unfold target floor
  omega

theorem large_amount (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, a*(n+1)^d < 2^(amount n-1) := by
  have hh : PolynomiallyBounded (fun i => ((i+1)*d+a.size+2)*(20720*(i+6))) := by fun_prop
  obtain ⟨b,hb⟩ := eventually_atTop.mp hh.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  have hs : b < n.size := Nat.lt_size.mpr hn
  have hl : n.size*d+a.size+2 ≤ amount n := by
    unfold amount
    rw [Nat.le_div_iff_mul_le (by omega)]
    simpa only [Nat.sub_add_cancel (show 1 ≤ n.size by omega),
      show n.size-1+6 = n.size+5 by omega] using
      ((hb (n.size-1) (by omega)).trans_le (Nat.lt_size.mp (by omega : n.size-1 < n.size))).le
  have hu : n+1 ≤ 2^n.size := Nat.size_le.mp le_rfl
  calc
    _ ≤ 2^a.size * (2^n.size)^d :=
      Nat.mul_le_mul (Nat.size_le.mp le_rfl).le (Nat.pow_le_pow_left hu _)
    _ = 2^(a.size+n.size*d) := by rw [pow_add,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem eventually_positive : ∀ᶠ n : ℕ in atTop, 1 ≤ amount n := by
  filter_upwards [large_amount 1 0] with n hn
  by_contra h
  simp [show amount n = 0 by omega] at hn

theorem required (ha : Relay.Assisted f d) :
    ∀ᶠ n in atTop, 2*n+n/1294-310 ≤ Centered.excess (Master.language f) n := by
  filter_upwards [eventually_positive,large_amount 36 (d*2)] with n hn ht
  rw [pow_mul] at ht
  exact (margin n).trans ((alternative (f := f) (t := (n+1)^d) hn
    (fun b => ha n b)).resolve_right ht.not_ge)

end QGCT.Consistency.Fragment
