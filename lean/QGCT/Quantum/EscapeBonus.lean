module

public import QGCT.Quantum.EscapePrivate
public import QGCT.Quantum.EscapeSupply

/-!
# A second charge for readers forced outside the bounded region

Omitted two-reader labels with fully exposed successors or a shared low-use partner have a reserved reader that must escape. These extra exits are disjoint from the exits already counted for selected labels.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

def premium (A : Finset (Gain C (arcInputs m))) :=
  (refund A).filter fun i => Stem A i ∨ ∃ j g, j ≠ i ∧ Low C j ∧ Reads C i g ∧ Reads C j g

@[simp] lemma mem_premium : i ∈ premium A ↔
    i ∈ refund A ∧ (Stem A i ∨ ∃ j g, j ≠ i ∧ Low C j ∧ Reads C i g ∧ Reads C j g) :=
  mem_filter

lemma low_refund (hi : i ∈ refund A) : Low C i := by
  obtain ⟨_,_,h⟩ := mem_refund.mp hi
  exact low h.1

lemma eligible_reserved (hi : i ∈ omitted A) (e : Eligible A i g) :
    g ∈ reserved A := mem_union_right _ (mem_bonus.mpr ⟨i,hi,e⟩)

variable (f : Rigid A) (hc : C.Computes interpretation (single (directedHamiltonian m)))
  (hm : 2*(k+1)^t+2 < m)

include f hc hm

lemma stem_route (hi : i ∈ omitted A) (a : Stem A i) (er : Eligible A i r) :
    ∃ g, Eligible A i g ∧ ∃ h ∈ outer A k t, Feeds C g h := by
  obtain ⟨g,ne,eg⟩ := er.1.another
  by_cases he : g ∈ directSet A
  · obtain ⟨j,hj,ej⟩ := mem_first.mp he
    have lj := low (Arm.of_stem f.toFrame (retained hj) ej)
    have nji := ne_of_mem_of_not_mem hj (info hi).2.1
    exact ⟨r,er,one_survives f er.1 (eligible_reserved hi er) eg ne ej nji lj hc hm⟩
  have ag : Eligible A i g := ⟨Arm.of_stem f.toFrame a eg,he,.inl a⟩
  obtain ⟨d,ed,hd⟩ := two_survive f er.1 ag.1
    (eligible_reserved hi er) (eligible_reserved hi ag) ne hc hm
  rcases er.1.pair eg ne ed with rfl|rfl
  · exact ⟨_,er,hd⟩
  exact ⟨_,ag,hd⟩

lemma premium_route (hi : i ∈ premium A) :
    ∃ g, Eligible A i g ∧ ∃ h ∈ outer A k t, Feeds C g h := by
  obtain ⟨ir,h⟩ := mem_premium.mp hi
  obtain ⟨ho,r,er⟩ := mem_refund.mp ir
  rcases h with a|⟨j,g,nj,lj,eg,ej⟩
  · exact stem_route f hc hm ho a er
  by_cases ne : r = g
  · subst g
    exact stem_route f hc hm ho (er.2.2.resolve_right (fun u => nj (u _ ej).symm)) er
  exact ⟨r,er,one_survives f er.1 (eligible_reserved ho er) eg ne ej nj lj hc hm⟩

theorem premium_count (ht : 30 ≤ m) :
    (premium A).card + (supply C (directSet A) (outer A k t)).card ≤
      (supply C (reserved A) (outer A k t)).card := by
  let S := supply C (directSet A) (outer A k t)
  let T := supply C (reserved A) (outer A k t)
  have hS : S ⊆ T := supply_sub subset_union_left
  choose v hv he using fun i : ↥(premium A) => premium_route f hc hm i.property
  have h (i : ↥(premium A)) : i.val ∈ omitted A :=
    (mem_refund.mp (mem_premium.mp i.property).1).1
  have inj : Function.Injective v := fun i j e => Subtype.ext
    (Reclaim.unique ht hc (h i) (h j) (hv i) (e.symm ▸ hv j))
  have sub : univ.image v ⊆ T \ S := image_subset_iff.mpr fun i _ =>
    mem_sdiff.mpr ⟨mem_supply.mpr ⟨eligible_reserved (h i) (hv i),he i⟩,
      fun e => (hv i).2.1 (sub_supply e)⟩
  have hh : (premium A).card ≤ (T \ S).card := by
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using card_le_card sub
  exact (Nat.add_le_add_right hh _).trans_eq (card_sdiff_add_card_eq_card hS)

end QGCT.Quantum.Escape
