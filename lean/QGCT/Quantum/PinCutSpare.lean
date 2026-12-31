module

public import QGCT.Quantum.PinCutIntake

/-!
# Charging the shared direct exits separately

If one reader of a selected label also reads an omitted stem, the other reader must escape. Thus every escaping shared reader is in excess of the basic charge of one per selected label.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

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

def SharedStem (A : Finset (Gain C (arcInputs m))) (g : Fin C.size) :=
  ∃ i ∈ omitted A, Stem A i ∧ Reads C i g

def spare (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (supply C (directSet A) (outer A k t)).filter (SharedStem A)

include f hm hc

lemma other_survives (ht : 2*(k+1)^t+2 < m) (hi : i ∈ selected A) :
    ∃ g, Reads C i g ∧ g ∈ supply C (directSet A) (outer A k t) \ spare A k t := by
  obtain ⟨g,eg,e⟩ := survives f hi hc ht
  have hg := mem_supply.mpr ⟨mem_first.mpr ⟨i,hi,eg⟩,e⟩
  by_cases he : g ∈ spare A k t
  swap
  · exact ⟨g,eg,mem_sdiff.mpr ⟨hg,he⟩⟩
  obtain ⟨j,hj,sj,ej⟩ := (mem_filter.mp he).2
  have n := ne_of_mem_of_not_mem hi (info hj).2.1
  have ag := Arm.of_stem f.toFrame (retained hi) eg
  have bj := Arm.of_stem f.toFrame sj ej
  obtain ⟨r,ne,er⟩ := ag.another
  have ar := Arm.of_stem f.toFrame (retained hi) er
  have d : r ∈ directSet A := mem_first.mpr ⟨i,hi,er⟩
  have hr := one_survives f ar (mem_union_left _ d) eg ne.symm ej n.symm (low bj) hc ht
  refine ⟨r,er,mem_sdiff.mpr ⟨mem_supply.mpr ⟨d,hr⟩,?_⟩⟩
  intro h
  obtain ⟨l,hl,_,el⟩ := (mem_filter.mp h).2
  have eq := one_neighbor hc (hamiltonian_resilient (by omega)) f.toFrame (retained hi)
    ⟨n,g,eg,ej⟩ ⟨ne_of_mem_of_not_mem hi (info hl).2.1,r,er,el⟩
  exact Arm.different f ag bj n er (eq.symm ▸ el) ne

theorem spare_count (ht : 2*(k+1)^t+2 < m) :
    (selected A).card+(spare A k t).card ≤ (supply C (directSet A) (outer A k t)).card := by
  choose v hv he using fun i : ↥(selected A) => other_survives f hm hc ht i.property
  have inj : Function.Injective v := fun i j e =>
    Subtype.ext ((independent f).distinct _ i.property _ j.property _ (hv i) (e.symm ▸ hv j))
  have hb := card_le_card (image_subset_iff.mpr fun i (_ : i ∈ univ) => he i)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at hb
  exact (Nat.add_le_add_right hb _).trans_eq (card_sdiff_add_card_eq_card (filter_subset _ _))

theorem price (ht : 2*(k+1)^t+2 < m) :
    11*(selected A).card+4*((refund A).card+(duplicate A).card)+2*(premium A).card+
      3*(spent A).card+6*(crowded A).card+3*(paid A).card+(spare A k t).card ≤
    3*C.size+3*((billable A k t).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1) := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have := wet_total A k t
  have := dry_count f hm hc
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := remainder_sum A k t (reserved A)
  have := wet_direct f k t
  have := wet_joint f k t
  have := wet_outer A k t
  have := spare_count f hm hc ht
  have := premium_count f hc ht hm
  omega

end QGCT.Quantum.PinCut
