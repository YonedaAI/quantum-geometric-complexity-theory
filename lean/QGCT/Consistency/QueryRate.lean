module

public import QGCT.Consistency.Readout

/-!
# Prices for arbitrarily many measured bits and label-dependent queries

The query charge is summed only on labels occurring on negative
inputs. A common step bound t gives the simpler tradeoff against
2^k times 36 t². There are no restrictions on the coherent state
space after observing the k bits.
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


variable {q' : BitString k → ℕ}

theorem separates (ht : tag ∉ exceptions G n r) : Separates G tag n := by
  intro x y hx hy hl hm he
  rw [←outside ht hx hl,←outside ht hy hm,he]

theorem Supports.alternative (h : Supports G n q') (r : ℕ) :
    charge (n-extent r) k ≤ cost G n ∨ 2^r ≤ budget G n q' := by
  by_cases he : ∃ u : BitString r, u ∉ exceptions G n r
  · obtain ⟨u,hu⟩ := he
    exact Or.inl (fixed_tag (separates hu))
  have ht : univ ⊆ exceptions G n r := fun u _ => of_not_not fun hu => he ⟨u,hu⟩
  simpa only [card_univ,BitString.card] using
    (Or.inr ((card_le_card ht).trans (h.count r)) :
      charge (n-extent r) k ≤ cost G n ∨ (univ : Finset (BitString r)).card ≤ budget G n q')

theorem tradeoff (h : Supports G n (fun _ => t)) (r : ℕ) :
    charge (n-extent r) k ≤ cost G n ∨ 2^r ≤ 2^k * (36*t^2) := by
  have hu := budget_le G n t
  rw [BitString.card] at hu
  exact (h.alternative r).imp_right fun hh => hh.trans hu

theorem assisted (h : Supports G n (fun _ => t)) :
    charge (n-extent (k+(2*t.size+6))) k ≤ cost G n := by
  apply (tradeoff h _).resolve_right
  rw [pow_add]
  have he : 36*t^2 < 2^(2*t.size+6) := by
    rw [show 2*t.size+6 = pins t-1 by unfold pins; omega]
    exact beyond t
  exact (Nat.mul_lt_mul_of_pos_left he (Nat.two_pow_pos k)).not_ge

theorem relay (h : AssistedAt f n t) : Supports (bit f) n (fun _ => t) := by
  intro a
  obtain ⟨Z,inst,D,ht,hh⟩ := h (a 0)
  exact ⟨Z,inst,D,ht,fun x hx he => hh _ hx (congrFun he 0)⟩

theorem one_bit (h : AssistedAt f n t) :
    charge (n-extent (pins t)) 1 ≤ Centered.excess (Master.language f) n := by
  rw [←bit_cost,show pins t = 1+(2*t.size+6) by unfold pins; omega]
  exact assisted (relay h)

end QGCT.Consistency.Signals
