module

public import QGCT.Consistency.QueryRate

/-!
# A uniform strict gain above twice the full unpadded length

Allow a growing number of visible bits and polynomially many
coherent witness queries. For k ≤ n/(20720(n.size+5)) the
preprocessing cost still exceeds twice n by n/160 up to a
constant, while the remaining query obstruction beats every
polynomial.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open Filter

def totalTags (n : ℕ) := 2*amount n

def threshold (n : ℕ) := 2*n+n/160-311

theorem overhead (n : ℕ) : 1295*extent (totalTags n) ≤ n := by
  have ha : amount n*(20720*(n.size+5)) ≤ n := Nat.div_mul_le_self _ _
  have hh : 103600 * amount n ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 103600 ≤ 20720*(n.size+5))).trans ha
  have hs : (totalTags n).size ≤ n.size :=
    Nat.size_le.mpr ((show totalTags n ≤ n by unfold totalTags; omega).trans_lt
      (Nat.size_le.mp le_rfl))
  calc
    _ = amount n*(2590*(8*(totalTags n).size+35)) := by unfold extent totalTags; ring
    _ ≤ amount n*(20720*(n.size+5)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := ha

theorem margin (hk : k ≤ amount n) : threshold n ≤ charge (n-extent (totalTags n)) k := by
  have hh : 103600*k ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul hk (show 103600 ≤ 20720*(n.size+5) by omega)).trans
      (Nat.div_mul_le_self _ _)
  have := overhead n
  unfold threshold charge
  omega

theorem alternative (hk : k ≤ amount n) (h : Supports G n (fun _ => t)) :
    threshold n ≤ cost G n ∨ 2^(amount n) ≤ 36*t^2 := by
  apply (tradeoff h (totalTags n)).imp (fun h => (margin hk).trans h)
  intro hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (show k+amount n ≤ totalTags n by
    unfold totalTags; omega)).trans hh

theorem required (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k ≤ amount n, ∀ G : Word → BitString k,
      Supports G n (fun _ => (n+1)^d) → threshold n ≤ cost G n := by
  filter_upwards [large_amount 36 (d*2)] with n hn
  rw [pow_mul] at hn
  intro k hk G h
  exact (alternative hk h).resolve_right
    (hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).not_ge

theorem full_input (h : Relay.Assisted f d) :
    ∀ᶠ n in atTop, 2*n+n/160-311 ≤ Centered.excess (Master.language f) n := by
  filter_upwards [required d,eventually_positive] with n hn ha
  rw [←bit_cost]
  exact hn 1 ha _ (relay (fun b => h n b))

end QGCT.Consistency.Signals
