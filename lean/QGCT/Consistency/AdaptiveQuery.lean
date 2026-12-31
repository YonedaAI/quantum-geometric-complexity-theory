module

public import QGCT.Consistency.AdaptiveBounds
public import QGCT.Consistency.QueryTape

/-!
# The robust coherent-query tradeoff persists under adaptive calls

A classical adaptive path pays the sum of sequential costs. The
coherent verifier after that path needs to be correct only on
canonical width-two tests outside the declared exceptional set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


open Filter

variable {u : ℕ} {L : Word → Word} {E : Finset Word} {tag : BitString r}

theorem Adaptive.dark (H : Adaptive n L b u t) (ha : extent r+80+span d p = n)
    (hd : r.size+3 ≤ d) (ht : t < 8*(h*(h+1))) (hu : tag ∉ lit L n r E) :
    2^d + 1 - 2^(h+u) ≤ (stripped E tag).card := by
  let R := (univ : Finset (Name d)) \ damaged (stripped E tag) p univ
  have he : (Locks.code tag ++ top).length + span d p = n := by
    rw [List.length_append,Locks.code_size,top_size,ha]
  have hn (i : Name d) : entry (Locks.code tag ++ top) p i i ∉ Prefix.sat.language :=
    fun hh => (compared tag hd p i i).mp hh rfl
  have hs : Separates L (Locks.code tag ++ top) p R :=
    fun _ _ _ hl he _ => of_not_not (fun hi => hu (rivals ha hd hi (mem_sdiff.mp hl).2 he))
  have hv := H.ceiling he hn ht _ hs
  have hw := card_sdiff_add_card_eq_card (show damaged (stripped E tag) p
    (univ : Finset (Name d)) ⊆ univ from subset_univ _)
  change R.card + _ = _ at hw
  rw [card_univ,show Fintype.card (Name d) = 2^d by simp [Name]] at hw
  have hg := damaged_le (stripped E tag) p (univ : Finset (Name d))
  omega

theorem Adaptive.edits (H : Adaptive n L b u t) (ha : extent r+80+span d p = n)
    (hd : r.size+3 ≤ d) (ht : t < 8*(h*(h+1))) (E : Finset Word) :
    (2^r - (lit L n r E).card) * (2^d+1 - 2^(h+u)) ≤ E.card := by
  let U := (lit L n r E)ᶜ
  have hc : U.card = 2^r - (lit L n r E).card := by
    rw [show U = _ from rfl,card_compl,BitString.card]
  rw [← hc,← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ hu => H.dark ha hd ht (mem_compl.mp hu))).trans (counted E U)

theorem Adaptive.tradeoff (H : Adaptive n L b u t) (hc : Tested L n q E)
    (ha : extent r+16*r.size+331 ≤ n) :
    (n-extent r-283-16*(u+1))^2 ≤ 32*t ∨
    (2^r - 2^b*(36*q^2)) * (2^((n-299-extent r)/16)+1) ≤ E.card := by
  apply or_iff_not_imp_left.mpr
  intro ht
  obtain ⟨d,p,hs⟩ := Frame.every_length (show 315 ≤ n-extent r by omega)
  have hw := hs.dense
  have he := hs.placed
  obtain ⟨hi,hb⟩ := threshold hs (lt_of_not_ge ht)
  apply le_trans _ (H.edits (d := d) (p := p) (r := r) (by omega) (by omega) hb E)
  apply Nat.mul_le_mul (Nat.sub_le_sub_left (hc.capacity H.numbered r) _)
  have hv : 2^((n-299-extent r)/16) ≤ 2^(d-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [show d-(u+1)+u = d-1 by omega]
  omega

theorem Adaptive.full_input (H : Adaptive n L b u t) (hc : Tested L n q E)
    (hn : 2304 ≤ n) (hw : u ≤ quota n) (hb : b < quota n)
    (he : E.card ≤ 2^(quota n-1+n/32)) :
    n^2 ≤ 128*t ∨ 2^(quota n-b-1) ≤ 36*q^2 := by
  apply or_iff_not_imp_right.mpr
  intro hq
  have hh := (H.tradeoff hc (Locks.room hn).2.1).resolve_right
    (paid hn hb (lt_of_not_ge hq) he).not_ge
  apply (slack (b := u) (K := 0) hn (by omega)).trans
  apply le_trans _ (show 4*(32*t) ≤ 128*t by omega)
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans hh)

theorem stable (d : ℕ) :
    ∀ᶠ n in atTop, ∀ b ≤ quota n/2, ∀ u ≤ quota n, ∀ (L : Word → Word) t (E : Finset Word),
    E.card ≤ 2^(quota n-1+n/32) → Adaptive n L b u t → Tested L n ((n+1)^d) E →
      n^2 ≤ 128*t := by
  filter_upwards [eventually_ge_atTop 2304,Fragment.large_amount 36 (d*2)] with n hn ht
  intro b hb u hw L t E he H h
  have hu : 2*Fragment.amount n ≤ quota n := by
    unfold quota Fragment.amount
    rw [Nat.le_div_iff_mul_le (by omega)]
    let a := n/(20720*(n.size+5))
    calc
      _ = a*(64*(n.size+5)) := by unfold a; ring
      _ ≤ a*(20720*(n.size+5)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := Nat.div_mul_le_self _ _
  rw [pow_mul] at ht
  have := (Locks.room hn).1
  apply (H.full_input h hn hw (by omega) he).resolve_right
  exact (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))).not_ge

end QGCT.Consistency.Stack
