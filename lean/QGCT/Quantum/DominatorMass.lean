module

public import QGCT.Quantum.DominatorCut
import Mathlib.Tactic.Ring

/-!
# Residual support and the probability of a crossing

The minimum residual support is taken over all single-wire deletions
strictly below the output, as well as no deletion. A two-set certificate
keeps the source tail independent of the number of candidate wires.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Cone.Demand

namespace QGCT.Quantum.Cone.Dominator

variable {m n q : ℕ} (C : Circuit signature n 1)

def mass (w : Wire n C.size) :=
  ((groups C w).image (fun A => (inputs C w \ A).card)).min'
    ((show (groups C w).Nonempty from ⟨∅,mem_insert_self _ _⟩).image _)

def width (w : Wire n C.size) := max 1 (mass C w)

lemma positive_width (w : Wire n C.size) : 0 < width C w := le_max_left 1 _

lemma mass_le (w : Wire n C.size) (A : Finset (Fin n)) (ha : A ∈ groups C w) :
    mass C w ≤ (inputs C w \ A).card :=
  min'_le _ _ (mem_image_of_mem (fun A => (inputs C w \ A).card) ha)

lemma attained (w : Wire n C.size) :
    ∃ A ∈ groups C w, (inputs C w \ A).card = mass C w := by
  unfold mass
  exact mem_image.mp (min'_mem _ _)

lemma mass_support (w : Wire n C.size) : mass C w ≤ (inputs C w).card := by
  simpa only [sdiff_empty] using mass_le C w ∅ (mem_insert_self _ _)

lemma mass_delete (v w : Wire n C.size) (hr : v.rank < w.rank) :
    mass C w ≤ (residual C v w).card := by
  rw [← remaining]
  exact mass_le C _ _ ((mem_groups _ _ _).mpr (Or.inr ⟨v,hr,rfl⟩))

lemma cover (w : Wire n C.size) :
    ∃ L R : Finset (Fin n), mass C w ≤ 3*L.card ∧ mass C w ≤ 3*R.card ∧
      ∀ Q, (split C Q).owner w = true → Disjoint L Q ∨ Disjoint R Q := by
  obtain ⟨L,R,hL,hR,h⟩ := witnesses (nested C w) (groups_subset C w)
    (mass_support C w) (mass_le C w)
  refine ⟨L,R,hL,hR,fun Q ho => ?_⟩
  obtain ⟨A,ha,hd⟩ := (owner C Q w).mp ho
  exact (h A ha).imp (fun hs => disjoint_of_subset_left hs hd)
    (fun hs => disjoint_of_subset_left hs hd)

variable (G : Circuit signature (m*m) 1)

abbrev crossing := Duplex.edges (split G)

lemma source (hq : 1 ≤ q) (p : G.Slot) :
    mean (crossing G) q p * width G (G.slotWire p) ≤ 8*q := by
  let w := G.slotWire p
  obtain ⟨L,R,hL,hR,h⟩ := cover G w
  let av (B : Finset (Fin (m*m))) := avoids (Perm (Fin m)) q B
  have hs : (univ.filter fun x : Trial m q => p ∈ crossing G (queries x)) ⊆ av L ∪ av R := by
    intro x hx
    have he := h (queries x) (mem_filter.mp (mem_filter.mp hx).2).2.1
    exact mem_union.mpr (he.imp
      (fun hd => mem_filter.mpr ⟨mem_univ _,disjoint_of_subset_right subset_union_right hd⟩)
      (fun hd => mem_filter.mpr ⟨mem_univ _,disjoint_of_subset_right subset_union_right hd⟩))
  have ht : count (crossing G) q p ≤ (av L).card + (av R).card :=
    (card_le_card hs).trans (card_union_le _ _)
  let T := Fintype.card (Trial m q)
  have hu (B) (hB : mass G w ≤ 3*B.card) : (av B).card * width G w ≤ 3*(T*q) := by
    rw [width]
    rcases le_total (mass G w) 1 with hb | hb
    · rw [max_eq_left hb,mul_one]
      have hh : (av B).card ≤ T*q := (card_le_univ _).trans (Nat.le_mul_of_pos_right _ hq)
      omega
    rw [max_eq_right hb]
    apply (Nat.mul_le_mul_left _ hB).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (avoids_card hq B)
  have hc : count (crossing G) q p * width G w ≤ 8*q*T := by
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [add_mul]
    linarith only [hu L hL,hu R hR,Nat.zero_le (T*q)]
  rw [mean,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hc

lemma target (hm : 4 < m) (hq : 1 ≤ q) (hq' : q ≤ m) (p : G.Slot) :
    mean (crossing G) q p * q ≤ 25 * width G (.gate p.1) := by
  let w : Wire (m*m) G.size := .gate p.1
  obtain ⟨A,hA,he⟩ := attained G w
  let B := inputs G w \ A
  have hs : (univ.filter fun x : Trial m q => p ∈ crossing G (queries x)) ⊆
      univ.filter fun x : Trial m q => ¬Disjoint B (queries x) := by
    intro x hx
    have hn := (mem_filter.mp (mem_filter.mp hx).2).2.2
    exact mem_filter.mpr ⟨mem_univ _,fun hd => hn ((owner G (queries x) w).mpr ⟨A,hA,hd⟩)⟩
  have ht := (Nat.mul_le_mul_right q (card_le_card hs)).trans (hits_card hm hq' B)
  have hu : count (crossing G) q p * q ≤ 25 * width G w * Fintype.card (Trial m q) := by
    rw [Nat.mul_comm _ (Fintype.card _)]
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (he.le.trans (le_max_right _ _))))
  rw [mean,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hu

end QGCT.Quantum.Cone.Dominator
