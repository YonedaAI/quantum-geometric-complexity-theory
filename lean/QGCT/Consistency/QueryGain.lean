module

public import QGCT.Consistency.ImprovedRate

/-!
# Many visible bits and unbounded coherent workspace

Select twice as many pins as the number of allowed output
bits. The unspent tag budget still beats every polynomial, so
the gain above twice the entire input length remains linear.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


open Filter

variable {G : Word → BitString k} {t : ℕ}

def threshold (n : ℕ) := 2*n+n/40-72

theorem margin (hk : k ≤ amount n) :
    threshold n ≤ charge (n-extent (Signals.totalTags n)) k := by
  have hh : 103600*k ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul hk (show 103600 ≤ 20720*(n.size+5) by omega)).trans
      (Nat.div_mul_le_self _ _)
  have := Signals.overhead n
  unfold threshold charge
  omega

theorem margin_one (n : ℕ) :
    threshold n ≤ charge (n-extent (Signals.totalTags n)) 1 := by
  by_cases ha : 1 ≤ amount n
  · exact margin ha
  have hg : Signals.totalTags n = 0 := by unfold Signals.totalTags; omega
  rw [hg,extent,zero_mul,Nat.sub_zero]
  unfold threshold charge
  omega

theorem alternative (hk : k ≤ amount n) (h : Signals.Supports G n (fun _ => t)) :
    threshold n ≤ Signals.cost G n ∨ 2^(amount n) ≤ 36*t^2 := by
  apply (gate_or_queries h (Signals.totalTags n)).imp (fun h => (margin hk).trans h)
  intro hh
  rw [Signals.energy_const] at hh
  have hu := hh.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  rw [BitString.card] at hu
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (show k+amount n ≤ Signals.totalTags n by
    unfold Signals.totalTags; omega)).trans hu

theorem required (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k ≤ amount n, ∀ G : Word → BitString k,
      Signals.Supports G n (fun _ => (n+1)^d) → threshold n ≤ Signals.cost G n := by
  filter_upwards [large_amount 36 (d*2)] with n hn
  rw [pow_mul] at hn
  intro k hk G h
  exact (alternative hk h).resolve_right
    (hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).not_ge

theorem full_input (h : Relay.Assisted f d) :
    ∀ᶠ n in atTop, 2*n+n/40-72 ≤ Centered.excess (Master.language f) n := by
  filter_upwards [required d,eventually_positive] with n hn ha
  rw [←Signals.bit_cost]
  exact hn 1 ha _ (Signals.relay (fun b => h n b))

end QGCT.Consistency.LocalBits
