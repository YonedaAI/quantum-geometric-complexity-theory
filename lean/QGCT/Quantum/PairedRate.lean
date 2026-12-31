module

public import QGCT.Quantum.PairedDouble

/-!
# Charging both readings when they leave the bounded region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {d u y : Fin C.size} {l : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

open QGCT.Quantum.Tripod (inner)

include f hm hc ht

theorem outgoing :
    (premium A).card+(strong A k t).card + (Escape.supply C (directSet A) (outer A k t)).card ≤
      (Escape.supply C (reserved A) (outer A k t)).card := by
  let S := Escape.supply C (directSet A) (outer A k t)
  let T := Escape.supply C (reserved A) (outer A k t)
  have hS : S ⊆ T := supply_sub subset_union_left
  have ho {i} (hi : i ∈ premium A) : i ∈ omitted A :=
    (mem_refund.mp (mem_premium.mp hi).1).1
  let U := escapes A k t
  have hu : (premium A).biUnion U ⊆ T \ S := by
    intro g hg
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
    obtain ⟨a,e⟩ := (mem_filter.mp he).2
    exact mem_sdiff.mpr ⟨mem_supply.mpr ⟨eligible_reserved (ho hi) a,e⟩,
      fun h => a.2.1 (sub_supply h)⟩
  have hd : Set.PairwiseDisjoint (↑(premium A)) U := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne (Reclaim.unique hm hc (ho hi) (ho hj)
      (mem_filter.mp h).2.1 (mem_filter.mp h').2.1)
  have hh (i) (hi : i ∈ premium A) :
      1+(if i ∈ strong A k t then 1 else 0) ≤ (U i).card := by
    split
    · rename_i h
      exact (mem_filter.mp h).2.2
    obtain ⟨g,e⟩ := premium_route f hc ht hi
    exact card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have hb := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr (show strong A k t ⊆ premium A from filter_subset _ _),
    ← card_biUnion hd] at hb
  exact (Nat.add_le_add_right (hb.trans (card_le_card hu)) _).trans_eq
    (card_sdiff_add_card_eq_card hS)

lemma balance :
    4*(selected A).card+(refund A).card+(duplicate A).card+(premium A).card+(strong A k t).card+
      (spent A).card+2*(crowded A).card+(paid A).card+(inner A k t).card ≤
    C.size+(narrow A).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1+(remainder A k t (directSet A)).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have := wet_total A k t
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := wet_outer A k t
  have := outgoing f hm hc ht
  have := dry_count f hm hc
  have := card_le_card (show billable A k t ⊆ narrow A from filter_subset _ _)
  unfold Tripod.inner
  omega

theorem rate :
    k*(4*(selected A).card+(refund A).card+(duplicate A).card+(premium A).card+(strong A k t).card+
      (spent A).card+2*(crowded A).card+(paid A).card) ≤
    k*(C.size+(narrow A).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1+(Grove.terminals A k t).card)+C.size := by
  linarith only [Nat.mul_le_mul_left k (balance f hm hc ht),Grove.direct f k t]


end QGCT.Quantum.Paired
