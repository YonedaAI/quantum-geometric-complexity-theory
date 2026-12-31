module

public import QGCT.Consistency.LabelQuery

/-!
# A quadratic price lower bound robust to exponentially many errors

At length n, take r = n / (32 (n.size+5)). When the output and
negative-label description fit in r bits, any procedure with
32BT too small must use exponentially many coherent queries in
r minus the negative-label length. This persists under more
than 2^(n/32) arbitrary erroneous words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


open Filter

variable {E : Finset Word} {L : Word → Word}

theorem Probe.tradeoff [Finite Q] (H : Probe M L n K T S) (hc : Numbered L n b)
    (h : Tested L n t E) (ha : extent r+16*r.size+331 ≤ n) :
    (n-extent r-299-16*(b+K+1))^2 ≤ 32*(costBits k Q T S*T) ∨
    (2^r - 2^b*(36*t^2)) * (2^((n-299-extent r)/16)+1) ≤ E.card := by
  apply or_iff_not_imp_left.mpr
  intro hb
  have hh : Cheap L n K b (costBits k Q T S*T) :=
    ⟨hc,k,Q,inferInstance,M,T,S,H,le_rfl⟩
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (h.capacity hc r) _)).trans
    (hh.dark_cost ha (lt_of_not_ge hb) E)

theorem slack (hn : 2304 ≤ n) (hw : b+K ≤ quota n) :
    n^2 ≤ 4*(n-extent (quota n)-299-16*(b+K+1))^2 := by
  have hu := Locks.budget n
  have hh : quota n*160 ≤ n :=
    (Nat.mul_le_mul_left _ (show 160 ≤ 32*(n.size+5) by omega)).trans (Nat.div_mul_le_self _ _)
  have hl : n ≤ 2*(n-extent (quota n)-299-16*(b+K+1)) := by omega
  rw [show 4 = 2^2 by rfl,← mul_pow]
  exact Nat.pow_le_pow_left hl _

theorem paid (hn : 2304 ≤ n) (hb : b < quota n) (ht : 36*t^2 < 2^(quota n-b-1))
    (he : E.card ≤ 2^(quota n-1+n/32)) :
    E.card < (2^quota n - 2^b*(36*t^2)) * (2^((n-299-extent (quota n))/16)+1) := by
  have hh : 2^b*(36*t^2) < 2^(quota n-1) := by
    apply (Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos b)).trans_eq
    rw [← pow_add,show b+(quota n-b-1) = quota n - 1 by omega]
  have hx : 2^(quota n) = 2^(quota n-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ quota n)]
  have hs := (Locks.room hn).2.2
  apply he.trans_lt
  rw [pow_add 2 (quota n-1)]
  exact Nat.mul_lt_mul_of_lt_of_le (by omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n/32 ≤ (n-299-extent (quota n))/16 by omega)).trans (Nat.le_succ _))
    (Nat.succ_pos _)

theorem Probe.full_input [Finite Q] (H : Probe M L n K T S) (hc : Numbered L n b)
    (h : Tested L n t E) (hn : 2304 ≤ n) (hw : b+K ≤ quota n) (hb : b < quota n)
    (he : E.card ≤ 2^(quota n-1+n/32)) :
    n^2 ≤ 128*(costBits k Q T S*T) ∨ 2^(quota n-b-1) ≤ 36*t^2 := by
  apply or_iff_not_imp_right.mpr
  intro ht
  have hh := (H.tradeoff hc h (Locks.room hn).2.1).resolve_right
    (paid hn hb (lt_of_not_ge ht) he).not_ge
  exact (slack hn hw).trans ((Nat.mul_le_mul_left 4 hh).trans_eq (by ring))

theorem full_input [Finite Q] (H : ∀ x : Word, x.length = n →
    M.ComputesInTimeAndSpace x (List.ofFn (G x)) T S)
    (h : LocalBits.SupportsAway G n t E) (hn : 2304 ≤ n) (hw : 2*K ≤ quota n)
    (he : E.card ≤ 2^(quota n-1+n/32)) :
    n^2 ≤ 128*(costBits k Q T S*T) ∨ 2^(quota n-K-1) ≤ 36*t^2 := by
  have := (Locks.room hn).1
  exact (reported H).full_input (numbered G n) (tested h) hn (by omega) (by omega) he

theorem stable (d : ℕ) :
    ∀ᶠ n in atTop, ∀ K ≤ quota n/2, ∀ G : Word → BitString K, ∀ E : Finset Word,
    E.card ≤ 2^(quota n-1+n/32) → LocalBits.SupportsAway G n ((n+1)^d) E →
    ∀ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ),
    (∀ x : Word, x.length = n → M.ComputesInTimeAndSpace x (List.ofFn (G x)) T S) →
      n^2 ≤ 128*(costBits k Q T S*T) := by
  filter_upwards [eventually_ge_atTop 2304,Fragment.large_amount 36 (d*2)] with n hn ht
  intro K hw G E he h k Q hQ M T S H
  have hu : 2*Fragment.amount n ≤ quota n := by
    unfold quota Fragment.amount
    rw [Nat.le_div_iff_mul_le (by omega)]
    let a := n/(20720*(n.size+5))
    calc
      _ = a*(64*(n.size+5)) := by unfold a; ring
      _ ≤ a*(20720*(n.size+5)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := Nat.div_mul_le_self _ _
  rw [pow_mul] at ht
  apply (full_input H h hn (by omega) he).resolve_right
  exact (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))).not_ge

end QGCT.Consistency.Messages
