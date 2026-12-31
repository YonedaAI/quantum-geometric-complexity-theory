module

public import QGCT.Consistency.SparseCost

/-!
# A single label with many orthogonal positive rows

The gate-versus-query tradeoff has a formulation intrinsic to
the report map. If the full SAT table would cost more than the
restriction bound, then one mixed label contains many positive
samples with pairwise disjoint witness supports.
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


open QGCT.Sight

variable {α : Type*} {L : Word → α} {q' : α → ℕ}

structure Fiber (L : Word → α) (n p : ℕ) where
  base : Word
  sample : Fin p → Word
  base_length : base.length = n
  sizes : ∀ i, (sample i).length = n
  dark : base ∉ Prefix.sat.language
  lit : ∀ i, sample i ∈ Prefix.sat.language
  same : ∀ i, L (sample i) = L base
  disjoint : ∀ i j w, Relay.row n (sample i) w = true → Relay.row n (sample j) w = true → i = j

theorem Fiber.bound (C : Fiber L n p) (h : Supports L n q') :
    p ≤ 36*(q' (L C.base))^2 := by
  obtain ⟨Z,inst,D,ht,hh⟩ := h (L C.base)
  have off (w) : Relay.row n C.base w = false :=
    Bool.eq_false_iff.mpr fun h => C.dark ((Relay.row_iff C.base_length).mpr ⟨w,h⟩)
  have hu := obstruction D (Relay.row n C.base)
    (fun i => Relay.row n (C.sample i)) off C.disjoint
    ((hh _ C.base_length rfl).2 C.dark)
    (fun i => (hh _ (C.sizes i) (C.same i)).1 (C.lit i))
  rw [Fintype.card_fin] at hu
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

variable [Fintype α]

theorem fiber (hr : r ≤ 2^m) {a : α} (hd : a ∈ liable L (Master.length m r)) :
    Nonempty (Fiber L (Master.length m r) (block L m r a).card) := by
  obtain ⟨y,hy,hn,he⟩ := (mem_filter.mp (mem_inter.mp hd).1).2
  let A := block L m r a
  have hu (u : ↥A) : ∃ x : Word, x.length = m ∧
      x ∈ Prefix.sat.language ∧ L (Master.stamp m u.val ++ x) = a :=
    (mem_filter.mp u.property).2
  choose x hx hp hf using hu
  let g := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨y,fun i => Master.stamp m (g i).val ++ x (g i),hy,
    fun i => Master.size _ hr (hx (g i)),hn,fun i => (Master.transparent _ (hx _)).mpr (hp _),
    fun _ => (hf _).trans he.symm,?_⟩
  intro i j w hi hj
  exact g.injective (Subtype.ext (Master.disjoint hi hj))

theorem liable_card (L : Word → α) (n : ℕ) :
    (liable L n).card ≤ min (negative L n).card (positive L n).card :=
  le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)

theorem liable_le (G : Word → BitString k) (n : ℕ) :
    (liable G n).card ≤ minority G n := liable_card _ _

theorem many (hr : r ≤ 2^m) (hp : minority G (Master.length m r)*p < 2^r)
    (hc : bill G (Master.length m r) < Centered.excess Prefix.sat.language m) :
    ∃ q > p, Nonempty (Fiber G (Master.length m r) q) := by
  by_contra hn
  have hs (a) (ha : a ∈ liable G (Master.length m r)) : (block G m r a).card ≤ p :=
    le_of_not_gt fun h => hn ⟨_,h,fiber hr ha⟩
  have he : (exposed G m r).card ≤ minority G (Master.length m r)*p := by
    apply card_biUnion_le.trans
    apply (sum_le_sum hs).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (liable_le _ _)
  exact hc.not_ge ((unexposed hr (he.trans_lt hp)).trans (avoid_cost _ _))

theorem flexible (G : Word → BitString k) (hr : r ≤ 2^m)
    (hp : minority G (Master.length m r)*p < 2^r) :
    Centered.excess Prefix.sat.language m ≤ bill G (Master.length m r) ∨
      ∃ q > p, Nonempty (Fiber G (Master.length m r) q) :=
  or_iff_not_imp_left.mpr fun h => many hr hp (lt_of_not_ge h)

end QGCT.Consistency.Signals
