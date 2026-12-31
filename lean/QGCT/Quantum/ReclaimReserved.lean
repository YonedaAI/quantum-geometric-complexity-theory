module

public import QGCT.Quantum.ReclaimIncidence

/-!
# Reserving additional direct-reader slots

The original merges still need an exit even after reserving every
eligible additional reader. If every exit entered the reserve, the
merge would be a private predecessor of a reserved reader.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l : Fin (m*m)}
  {g h r s : Fin C.size} {w : Wire (m*m) C.size}

abbrev directSet (A : Finset (Gain C (arcInputs m))) := first C (selected A)
abbrev merges (A : Finset (Gain C (arcInputs m))) := Ports.next C (selected A)

open Classical in
def bonus (A : Finset (Gain C (arcInputs m))) :=
  univ.filter fun g => ∃ i ∈ omitted A, Eligible A i g

@[simp] lemma mem_bonus : g ∈ bonus A ↔ ∃ i ∈ omitted A, Eligible A i g := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

def reserved (A : Finset (Gain C (arcInputs m))) := directSet A ∪ bonus A

def room (A : Finset (Gain C (arcInputs m))) := (reserved A)ᶜ \ spent A

def relay (A : Finset (Gain C (arcInputs m))) :=
  (merges A).filter fun h => ∃ k ∈ room A, Feeds C h k

lemma bonus_count (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (A : Finset (Gain C (arcInputs m))) :
    (refund A).card ≤ (bonus A).card := by
  choose q hq using fun i : ↥(refund A) => (mem_refund.mp i.property).2
  have hh (i : ↥(refund A)) := (mem_refund.mp i.property).1
  have hi : Function.Injective q := by
    intro i j he
    exact Subtype.ext (unique hm hc (hh i) (hh j) (hq i) (he.symm ▸ hq j))
  have hs : univ.image q ⊆ bonus A :=
    image_subset_iff.mpr fun i _ => mem_bonus.mpr ⟨_,hh i,hq i⟩
  simpa [card_image_of_injective _ hi] using card_le_card hs

lemma reserved_count (A : Finset (Gain C (arcInputs m))) :
    (reserved A).card = (directSet A).card+(bonus A).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro g hg hb
  obtain ⟨i,_,he⟩ := mem_bonus.mp hb
  exact he.2.1 hg

variable (f : Rigid A)
include f

lemma arm (hg : g ∈ reserved A) : ∃ i, Arm A i g := by
  rcases mem_union.mp hg with hg|hg
  · obtain ⟨i,hi,ei⟩ := mem_first.mp hg
    exact ⟨i,Arm.of_stem f.toFrame (retained hi) ei⟩
  obtain ⟨i,_,he⟩ := mem_bonus.mp hg
  exact ⟨_,he.1⟩

lemma clear (hg : g ∈ reserved A) : OpenGate A g := by
  obtain ⟨_,h⟩ := arm f hg
  exact h.open1 h.reads

lemma partition :
    (reserved A).card + (room A).card + (spent A).card = C.size := by
  have hs : spent A ⊆ (reserved A)ᶜ :=
    fun _ h => mem_compl.mpr (fun he => (clear f he).outside h)
  have he := card_add_card_compl (reserved A)
  rw [Fintype.card_fin] at he
  rw [add_assoc,room,card_sdiff_add_card_eq_card hs,he]

lemma forward (g) (hg : g ∈ reserved A) : ∃ k ∈ room A, Feeds C g k := by
  obtain ⟨i,u⟩ := arm f hg
  obtain ⟨k,ek⟩ := (clear f hg).next f.normal
  refine ⟨k,mem_sdiff.mpr ⟨mem_compl.mpr ?_,(u.clear.gate ek).outside⟩,ek⟩
  intro hh
  obtain ⟨_,a⟩ := arm f hh
  exact a.no_private ek (u.unique ek) (clear f hg)

lemma forward_both (hh : h ∈ merges A) :
    ∃ k ∈ (reserved A)ᶜ, Feeds C h k := by
  by_contra nh
  have hn (k) (e : Feeds C h k) : k ∈ reserved A :=
    Classical.byContradiction fun he => nh ⟨k,mem_compl.mpr he,e⟩
  have hc : Safe A 1 (.gate h) :=
    fun k e => ⟨clear f (hn k e),trivial⟩
  obtain ⟨g,hg,s,hs,ne⟩ := one_lt_card.mp (mem_filter.mp hh).2
  obtain ⟨dg,eg⟩ := mem_filter.mp hg
  obtain ⟨ds,es⟩ := mem_filter.mp hs
  obtain ⟨i,hi,ei⟩ := mem_first.mp dg
  obtain ⟨j,hj,ej⟩ := mem_first.mp ds
  have u : CoreMerge A i j g s h :=
    ⟨f.toFrame,retained hi,retained hj,ei,ej,ne,eg,es,hc,(independent f).distinct i hi j hj⟩
  obtain ⟨k,e⟩ := u.open_h.next f.normal
  obtain ⟨z,hz⟩ := arm f (hn k e)
  exact hz.no_private e (u.unique e) u.open_h

lemma disjoint : Disjoint (reserved A) (merges A) := by
  apply disjoint_left.mpr
  intro g hg hm
  obtain ⟨i,a⟩ := arm f hg
  obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp (mem_filter.mp hm).2
  rcases other (mem_filter.mp hr).2 (mem_filter.mp hs).2
      (fun h => ne (Wire.gate.inj h)) a.reads with e|e <;> contradiction

end QGCT.Quantum.Reclaim
