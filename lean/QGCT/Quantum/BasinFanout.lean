module

public import QGCT.Quantum.BasinPacking

/-!
# Forcing a full block with two users outside its reader pairs

The incoming leaves have distinct owners. Fix their bits to force
them all, then use rank induction to force every internal gate. Each
of the two external users now has a fixed operand.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

open QGCT.Quantum.Tripod (Preset Redundant Bypass Further Pruned preset_input open_layer
  safe_layer Pointer distinct)

include f hc ht

lemma leaf_assignment (y : Fin C.size) :
    ∃ z : BitString (m*m), ∀ g, Leaf A k t y g →
      Preset C z (owners A k t y) (.gate g) (bit C g) := by
  obtain ⟨v,hv,hi,he⟩ := select_leaves (k:=k) (t:=t) f hc ht y
  let z := Function.extend v (fun a => bit C a.val) (fun _ => false)
  refine ⟨z,?_⟩
  intro g hg
  let a : ↥(leaves A k t y) := ⟨g,mem_leaves.mpr hg⟩
  have ea : v a ∈ owners A k t y := he ▸ mem_image_of_mem _ (mem_univ a)
  have h : z (v a) = bit C g := hi.extend_apply _ _ _
  exact (preset_input C ea h).force ((retained (hv a).1).open1 (hv a).2).binary (hv a).2

theorem fanout (hy : y ∈ terminals A k t) (hw : 1 < (external A k t y).card) :
    y ∈ payable A k t := by
  obtain ⟨d,hd,b,hb,ne⟩ := one_lt_card.mp hw
  obtain ⟨z,fix⟩ := leaf_assignment (k:=k) (t:=t) f hc ht y
  let X := owners A k t y
  let W := rows A k t y
  let G : Finset (Fin C.size) := {d,b}
  let L := block A k t y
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
    exact not_reserved hg (us h)
  have count : (W ∪ G ∪ L).card = 3*X.card+1 := by
    unfold W G L X at *
    rw [card_union_of_disjoint ds,card_union_of_disjoint dl,card_pair ne,
      rows_size f hc ht hy,owners_size f hc ht hy]
    omega
  have hs (i) (hi : i ∈ X) : Stem A i := retained (mem_owners.mp hi).1
  have marking (r) (hr : r ∈ L) :
      Redundant C z X r ∧ ∃ c, Preset C z X (.gate r) c := by
    induction r using WellFounded.induction (measure Fin.val).wf with
    | h r ih =>
      have one (p) (hp : p ∈ directSet A ∪ L) (e : Feeds C p r) :
          ∃ b, Preset C z X (.gate p) b := by
        rcases mem_union.mp hp with h|h
        · exact ⟨_,fix p ⟨h,r,hr,e⟩⟩
        exact (ih p (before e) h).2
      obtain ⟨p,hp,q,hq,ep,eq,hpair⟩ := both hy hr
      obtain ⟨v,hv⟩ := one p hp ep
      obtain ⟨w,hw⟩ := one q hq eq
      exact ⟨hv.saved ep,_,hv.pair hw hpair⟩
  obtain ⟨_,htop⟩ := (marking y (in_block hy)).2
  refine mem_filter.mpr ⟨hy,⟨⟨y,X,z,W ∪ G ∪ L,∅,?_,count,?_,?_,?_,?_,?_,
      empty_subset _,by simp,?_⟩,rfl⟩⟩
  · unfold X
    rw [owners_size f hc ht hy]
    have := (full hy).2
    omega
  · exact fun i hi => (hs i hi).free
  · intro i hi
    obtain ⟨g,_,e⟩ := (mem_owners.mp hi).2
    exact ⟨g,e⟩
  · exact fun i hi g e => mem_union_left _ (mem_union_left _ (mem_first.mpr ⟨i,hi,e⟩))
  · intro g hg
    rcases mem_union.mp hg with h|h
    · exact Reclaim.clear f (us h)
    exact open_layer (in_layer h)
  · intro g hg
    rcases mem_union.mp hg with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl (rows_core h)
      exact user_claim (eu g h)
    exact Or.inl (Or.inl h)
  intro g hg _
  rcases mem_union.mp hg with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,ei⟩ := mem_first.mp h
      exact (preset_input C hi (show z i = z i from rfl)).saved ei
    exact htop.saved (eu g h)
  exact (marking g h).1

end QGCT.Quantum.Basin
