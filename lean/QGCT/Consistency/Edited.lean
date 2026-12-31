module

public import QGCT.Consistency.Common

/-!
# Robust query-gate alternative before any postprocessing

The coherent apparatus need only be accurate outside a chosen
finite error set. Error words may include shorter lengths as
well. Removing all tags hit by those words still leaves one
common label and disjoint positive witness supports.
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


open QGCT.Sight Filter
variable {G : Word → BitString k} {E : Finset Word} {tag : BitString r} {t : ℕ}

def SupportsAway (G : Word → BitString k) (n t : ℕ) (E : Finset Word) :=
  ∀ a : BitString k, ∃ (Z : Type) (_ : Fintype Z) (D : Process (BitString n) Z),
    D.steps ≤ t ∧
    ∀ x : Word, x.length = n → x ∉ E → G x = a →
      (x ∈ Prefix.sat.language → result D (Relay.row n x) ≤ 1/3) ∧
      (x ∉ Prefix.sat.language → 2/3 ≤ result D (Relay.row n x))

theorem Common.energy (C : Common G n r E) (h : SupportsAway G n t E) :
    C.tags.card ≤ 36*t^2 := by
  by_cases he : C.tags.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _
  obtain ⟨a,ha⟩ := he
  obtain ⟨Z,inst,D,ht,hh⟩ := h C.label
  have hp := C.pair a ha
  have hl : G (C.no a) = C.label := hp.equal.symm.trans (C.same a ha)
  have off (w) : Relay.row n (C.no a) w = false :=
    Bool.eq_false_iff.mpr fun h => hp.no ((Relay.row_iff hp.size').mpr ⟨w,h⟩)
  have ht' := obstruction D (Relay.row n (C.no a))
    (fun i : ↥C.tags => Relay.row n (C.yes i.val)) off
    (fun i j _ hi hj => Subtype.ext (C.disjoint i.property j.property hi hj))
    ((hh _ hp.size' (C.clean _ ha _ hp.right) hl).2 hp.no)
    (fun i => (hh _ (C.pair i.val i.property).size
      (C.clean _ i.property _ (C.pair _ i.property).left) (C.same _ i.property)).1
      (C.pair _ i.property).yes)
  rw [Fintype.card_coe] at ht'
  exact ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

theorem robust (h : SupportsAway G n t E) (r : ℕ) :
    charge (n-extent r) k ≤ Signals.cost G n ∨ 2^r ≤ E.card + 2^k*(36*t^2) := by
  apply or_iff_not_imp_left.mpr
  intro he
  obtain ⟨C⟩ := common E (lt_of_not_ge he)
  exact C.count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (C.energy h)) _)

theorem corrected (hk : k ≤ amount n) (h : SupportsAway G n t E)
    (ha : 0 < amount n) (he : E.card ≤ 2^(Signals.totalTags n-1))
    (ht : 36*t^2 < 2^(amount n-1)) : threshold n ≤ Signals.cost G n := by
  apply (margin hk).trans
  apply (robust h _).resolve_right
  have hh : 2^k*(36*t^2) < 2^(Signals.totalTags n-1) := by
    apply (Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos k)).trans_le
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold Signals.totalTags; omega)
  have hu : 2^(Signals.totalTags n) =
      2^(Signals.totalTags n-1) * 2 := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ Signals.totalTags n by
      unfold Signals.totalTags; omega)]
  omega

theorem stable (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k ≤ amount n, ∀ G : Word → BitString k, ∀ E : Finset Word,
      E.card ≤ 2^(Signals.totalTags n-1) → SupportsAway G n ((n+1)^d) E →
        threshold n ≤ Signals.cost G n := by
  filter_upwards [eventually_positive,large_amount 36 (d*2)] with n hn ht
  rw [pow_mul] at ht
  exact fun _ hk _ _ he h => corrected hk h hn he ht

end QGCT.Consistency.LocalBits
