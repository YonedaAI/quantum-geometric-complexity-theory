module

public import QGCT.Quantum.EscapeLevels

/-!
# Gate output slots when a receiver also has a raw input

A gate with a raw parent can receive at most one output from the tracked gate sets. This pays for such gates at the boundary of the retained region.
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

variable {X Y Z : Finset (Fin C.size)}

def supply (C : Circuit signature (m*m) 1) (X Y : Finset (Fin C.size)) :=
  X.filter fun g => ∃ h ∈ Y, Feeds C g h

@[simp] lemma mem_supply : g ∈ supply C X Y ↔ g ∈ X ∧ ∃ h ∈ Y, Feeds C g h := mem_filter

lemma sub_supply : supply C X Y ⊆ X := filter_subset _ _

def Pure (C : Circuit signature (m*m) 1) (h : Fin C.size) := ∀ i, ¬ Reads C i h

lemma pure_slots (C : Circuit signature (m*m) 1) (X : Finset (Fin C.size))
    (h : Fin C.size) :
    (slots C X h).card ≤ 1 + (if Pure C h then 1 else 0) := by
  split
  · exact slot_bound _ _
  next hr =>
    by_contra! hn
    obtain ⟨g,hg,r,er,ne⟩ := one_lt_card.mp hn
    apply hr
    intro j hj
    rcases other (mem_filter.mp hg).2 (mem_filter.mp er).2
      (fun e => ne (Wire.gate.inj e)) hj with e|e <;> contradiction

lemma supplies (hs : Disjoint X Y) :
    (supply C X Y).card+(supply C Y Y).card ≤ Y.card+(Y.filter (Pure C)).card := by
  let U := supply C X Y
  let V := supply C Y Y
  have hd : Disjoint U V := hs.mono sub_supply sub_supply
  have ho : ∀ g ∈ U ∪ V, ∃ h ∈ Y, Feeds C g h := by
    intro g hg
    rcases mem_union.mp hg with hu|hv
    · exact (mem_supply.mp hu).2
    exact (mem_supply.mp hv).2
  rw [← card_union_of_disjoint hd]
  refine (occupy _ _ ho).trans ((sum_le_sum (fun h _ => pure_slots C (U ∪ V) h)).trans_eq ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_boole]

lemma supply_sub (h : X ⊆ Y) : supply C X Z ⊆ supply C Y Z :=
  filter_subset_filter _ h

theorem surviving_count (f : Rigid A)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 2*(k+1)^t+2 < m) :
    (selected A).card ≤ (supply C (directSet A) (outer A k t)).card := by
  by_cases hn : (selected A).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨i,hi⟩ := hn
  obtain ⟨g,_⟩ := survives f hi hc hm
  let : Nonempty (Fin C.size) := ⟨g⟩
  choose! v hv he using fun i hi => survives f (i:=i) hi hc hm
  apply card_le_card_of_injOn v
  · intro i hi
    exact mem_supply.mpr ⟨mem_first.mpr ⟨i,hi,hv _ hi⟩,he _ hi⟩
  intro i hi j hj e
  exact (independent f).distinct _ hi _ hj (v i) (hv _ hi) (e.symm ▸ hv _ hj)

end QGCT.Quantum.Escape
