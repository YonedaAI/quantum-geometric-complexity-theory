module

public import QGCT.Quantum.TripodRows

/-!
# Ten gate payments on three prescribed inputs

When at least two users lie outside the six readers of the terminal, apply the controlling bit to each of the three leaves. The two internal gates then have fixed outputs, so the two external users each have a fixed input.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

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

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

include f hc ht

lemma leaf_assignment (hy : y ∈ terminals A k t) :
    ∃ z : BitString (m*m), ∀ g, Leaf A k t y g →
      Preset C z (owners A k t y) (.gate g) (bit C g) := by
  obtain ⟨v,hv,hi,he⟩ := select_leaves f hc ht hy
  let z := Function.extend v (fun a => bit C a.val) (fun _ => false)
  refine ⟨z,?_⟩
  intro g hg
  let a : ↥(leaves A k t y) := ⟨g,mem_leaves.mpr hg⟩
  have ea : v a ∈ owners A k t y := he ▸ mem_image_of_mem _ (mem_univ a)
  have h : z (v a) = bit C g := hi.extend_apply _ _ _
  exact (preset_input C ea h).force ((retained (hv a).1).open1 (hv a).2).binary (hv a).2

theorem fanout (hy : y ∈ terminals A k t) (hw : 1 < (external A k t y).card) :
    y ∈ payable A k t := by
  obtain ⟨R⟩ := shape hy
  obtain ⟨d,hd,b,hb,ne⟩ := one_lt_card.mp hw
  obtain ⟨z,fix⟩ := leaf_assignment f hc ht hy
  let X := owners A k t y
  let W := rows A k t y
  let G : Finset (Fin C.size) := {d,b}
  let L : Finset (Fin C.size) := {R.merge,y}
  have sub : W ⊆ reserved A := rows_direct.trans subset_union_left
  have ef (g) (hg : g ∈ G) : g ∈ external A k t y := by
    rcases mem_insert.mp hg with h|h
    · exact h.symm ▸ hd
    exact (mem_singleton.mp h).symm ▸ hb
  have eu (g) (hg : g ∈ G) : Feeds C y g := mem_users.mp (mem_sdiff.mp (ef g hg)).1
  have sup : G ⊆ reserved A := fun g hg => reserved_user hy (eu g hg)
  have dl : Disjoint W G := disjoint_right.mpr fun g hg => (mem_sdiff.mp (ef g hg)).2
  have us : W ∪ G ⊆ reserved A := union_subset sub sup
  have ds : Disjoint (W ∪ G) L := by
    apply disjoint_right.mpr
    intro g hg h
    rcases mem_insert.mp hg with e|e
    · exact double_out R.double (e ▸ us h)
    exact not_reserved hy (mem_singleton.mp e ▸ us h)
  have count : (W ∪ G ∪ L).card = 3*X.card+1 := by
    rw [card_union_of_disjoint ds,card_union_of_disjoint dl,card_pair ne,
      card_pair (before R.feeds).ne]
    unfold W X
    rw [rows_size f hc ht hy,owners_size f hc ht hy]
  have hs (i) (hi : i ∈ X) : Stem A i := retained (mem_owners.mp hi).1
  have hm := (fix R.first R.leaf₁).pair (fix R.second R.leaf₂) R.pair
  have htop := hm.pair (fix R.third R.leaf₃) R.top
  refine mem_filter.mpr ⟨hy,⟨⟨y,X,z,W ∪ G ∪ L,∅,?_,count,?_,?_,?_,?_,?_,
      empty_subset _,by simp,?_⟩,rfl⟩⟩
  · unfold X
    rw [owners_size f hc ht hy]
    decide
  · exact fun i hi => (hs i hi).free
  · intro i hi
    obtain ⟨g,_,e⟩ := (mem_owners.mp hi).2
    exact ⟨g,e⟩
  · exact fun i hi g e => mem_union_left _ (mem_union_left _ (mem_first.mpr ⟨i,hi,e⟩))
  · intro g hg
    rcases mem_union.mp hg with h|h
    · exact Reclaim.clear f (us h)
    rcases mem_insert.mp h with e|e
    · exact e.symm ▸ open_layer (mem_filter.mp R.double).1
    exact (mem_singleton.mp e).symm ▸ open_layer (in_layer hy)
  · intro g hg
    rcases mem_union.mp hg with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl (rows_core h)
      exact user_claim (eu g h)
    rcases mem_insert.mp h with e|e
    · exact Or.inl (Or.inl (e.symm ▸ R.base))
    exact Or.inl (Or.inl (Or.inl (mem_singleton.mp e)))
  intro g hg _
  rcases mem_union.mp hg with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,ei⟩ := mem_first.mp h
      exact (preset_input C hi (show z i = z i from rfl)).saved ei
    exact htop.saved (eu g h)
  rcases mem_insert.mp h with e|e
  · subst g
    exact (fix _ R.leaf₁).saved R.e₁
  rw [mem_singleton.mp e]
  exact hm.saved R.feeds

end QGCT.Quantum.Tripod
