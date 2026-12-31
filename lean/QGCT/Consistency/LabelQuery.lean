module

public import QGCT.Consistency.TaggedCost

/-!
# Coherent witness queries after a multi-output preprocessing stage

Only canonical formulas of width at most two outside E are tested.
The coherent process can depend arbitrarily on the full reported
output word. Counting uses only the number of distinct negative
outputs, even if positive reports are much longer.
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


open QGCT.Sight

variable {u v : BitString r} {E : Finset Word} {L : Word → Word} {x' y' : Word}

theorem Rivals.separate (h : Rivals L n E u x y) (h' : Rivals L n E v x' y')
    {w : BitString n} (hx : Relay.row n x w = true) (hx' : Relay.row n x' w = true) :
    u = v := by
  obtain ⟨i,hi⟩ := h.left
  obtain ⟨j,hj⟩ := h'.left
  rw [hi] at hx
  rw [hj] at hx'
  exact Locks.orthogonal hx hx'

structure Class (L : Word → Word) (n r b : ℕ) (E : Finset Word) where
  tags : Finset (BitString r)
  label : Word
  yes : BitString r → Word
  no : BitString r → Word
  count : (lit L n r E).card ≤ 2^b*tags.card
  pair : ∀ u ∈ tags, Rivals L n E u (yes u) (no u)
  same : ∀ u ∈ tags, L (no u) = label

theorem Numbered.common (H : Numbered L n b) (r : ℕ) (E : Finset Word) :
    Nonempty (Class L n r b E) := by
  obtain ⟨c,hc⟩ := H
  let U := lit L n r E
  have hx (u : BitString r) (hu : u ∈ U) : ∃ x y, Rivals L n E u x y := (mem_filter.mp hu).2
  choose! X Y hxy using hx
  let V (a : BitString b) := U.filter fun u => c (Y u) = a
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (V a).card) univ_nonempty
  have hi : U.card = ∑ z, (V z).card := card_eq_sum_card_fiberwise
    (f := fun u => c (Y u)) (fun _ _ => mem_univ _)
  have ht := hi.trans_le (sum_le_sum ha)
  rw [sum_const,smul_eq_mul,card_univ,BitString.card] at ht
  have hp (u) (h : u ∈ V a) : Rivals L n E u (X u) (Y u) := hxy _ (mem_filter.mp h).1
  by_cases hv : (V a).Nonempty
  · obtain ⟨v,hv⟩ := hv
    exact ⟨V a,L (Y v),X,Y,ht,hp,fun u hu => hc _ (hp u hu).neg _ (hp v hv).neg
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)⟩
  exact ⟨V a,[],X,Y,ht,hp,fun u hu => False.elim (hv ⟨u,hu⟩)⟩

def Tested (L : Word → Word) (n t : ℕ) (E : Finset Word) :=
  ∀ a : Word, ∃ (Z : Type) (_ : Fintype Z) (D : Process (BitString n) Z), D.steps ≤ t ∧
    ∀ x : Word, Canonical x → x.length = n → x ∉ E → L x = a →
      (x ∈ Prefix.sat.language → result D (Relay.row n x) ≤ 1/3) ∧
      (x ∉ Prefix.sat.language → 2/3 ≤ result D (Relay.row n x))

theorem Class.capacity (C : Class L n r b E) (H : Tested L n t E) : C.tags.card ≤ 36*t^2 := by
  by_cases he : C.tags.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _
  obtain ⟨u,hu⟩ := he
  obtain ⟨Z,inst,D,ht,hh⟩ := H C.label
  have hp := C.pair u hu
  have off (w) : Relay.row n (C.no u) w = false := Bool.eq_false_iff.mpr fun h =>
    hp.neg.2 ((Relay.row_iff hp.neg.1).mpr ⟨w,h⟩)
  have ht' := obstruction D (Relay.row n (C.no u))
    (fun i : ↥C.tags => Relay.row n (C.yes i.val)) off
    (fun i j _ hi hj => Subtype.ext ((C.pair _ i.property).separate
      (C.pair _ j.property) hi hj))
    ((hh _ hp.can' hp.neg.1 hp.free' (C.same u hu)).2 hp.neg.2)
    (fun i => (hh _ (C.pair _ i.property).can (C.pair _ i.property).size
      (C.pair _ i.property).free ((C.pair _ i.property).equal.trans
        (C.same _ i.property))).1 (C.pair _ i.property).good)
  rw [Fintype.card_coe] at ht'
  exact ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

theorem Tested.capacity (H : Tested L n t E) (hc : Numbered L n b) (r : ℕ) :
    (lit L n r E).card ≤ 2^b*(36*t^2) := by
  obtain ⟨C⟩ := hc.common r E
  exact C.count.trans (Nat.mul_le_mul_left _ (C.capacity H))

theorem tested (h : LocalBits.SupportsAway G n t E) : Tested (output G) n t E := by
  intro a
  by_cases ha : ∃ u : BitString K, List.ofFn u = a
  · obtain ⟨u,rfl⟩ := ha
    obtain ⟨Z,inst,D,ht,hh⟩ := h u
    exact ⟨Z,inst,D,ht,fun x _ hx he h => hh x hx he (List.ofFn_injective h)⟩
  obtain ⟨Z,inst,D,ht,_⟩ := h (fun _ => false)
  exact ⟨Z,inst,D,ht,fun x _ _ _ h => False.elim (ha ⟨G x,h⟩)⟩

end QGCT.Consistency.Messages
