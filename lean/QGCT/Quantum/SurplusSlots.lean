module

public import QGCT.Quantum.SurplusMerge

/-!
# Counting reader outputs and the next layer of private outputs

Write D for the number of reader gates, U for the remaining
gates, and M for the number of gates that consume two readers.
Reader outputs fill D slots, so D ≤ U+M. Both readers and such
merges require slots outside the reader set. Hence D+M ≤ 2U.
Since D is at least twice the number of ordinary variables, ten
times this number is at most three times the circuit size.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

lemma Rigid.reader_count (f : Rigid A) : 2*(labels A).card ≤ (direct A).card := by
  let D (i : Fin n) := readers C (.input i)
  have hp : (labels A : Set (Fin n)).PairwiseDisjoint D := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne
      (f.unique_reader (mem_labels.mp hi) (mem_labels.mp hj)
        (mem_filter.mp h).2 (mem_filter.mp h').2)
  have hb : (labels A).biUnion D ⊆ direct A := by
    exact biUnion_subset.mpr fun i hi _ hg =>
      mem_direct.mpr ⟨i,mem_labels.mp hi,(mem_filter.mp hg).2⟩
  refine le_trans ?_ (card_le_card hb)
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ labels A, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i hi => by
      obtain ⟨g,r,h,eg,er⟩ := (mem_labels.mp hi).pair
      exact one_lt_card.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,eg⟩,r,
        mem_filter.mpr ⟨mem_univ _,er⟩,h⟩

def slots (C : Circuit signature n 1) (D : Finset (Fin C.size)) (k : Fin C.size) :=
  D.filter fun g => Wire.gate g ∈ args C k

lemma slot_bound (D : Finset (Fin C.size)) (k : Fin C.size) :
    (slots C D k).card ≤ 2 :=
  (card_le_card_of_injOn Wire.gate (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Wire.gate.inj h)).trans (card_args C k)

lemma occupy (D U : Finset (Fin C.size))
    (h : ∀ g ∈ D, ∃ k ∈ U, Feeds C g k) :
    D.card ≤ ∑ k ∈ U, (slots C D k).card := by
  let T (g : Fin C.size) := U.filter fun k => Wire.gate g ∈ args C k
  calc
    _ = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ g ∈ D, (T g).card := sum_le_sum fun g hg => by
      obtain ⟨k,hk,e⟩ := h g hg
      exact card_pos.mpr ⟨k,mem_filter.mpr ⟨hk,e⟩⟩
    _ = _ := by
      have he : (∑ g ∈ D, ∑ k ∈ U, if Wire.gate g ∈ args C k then 1 else 0) =
          ∑ k ∈ U, ∑ g ∈ D, if Wire.gate g ∈ args C k then 1 else 0 := sum_comm
      simpa only [slots,T,sum_boole,Nat.cast_id] using he

def merges (A : Finset (Gain C E)) :=
  (direct A)ᶜ.filter fun k => 1 < (slots C (direct A) k).card

lemma Frame.forward (f : Frame A) (g : Fin C.size) (hg : g ∈ direct A) :
    ∃ k ∈ (direct A)ᶜ, Feeds C g k := by
  obtain ⟨i,a,eg⟩ := mem_direct.mp hg
  obtain ⟨k,e⟩ := (a.open1 eg).next f.normal
  exact ⟨k,mem_compl.mpr (f.after hg e),e⟩

lemma Rigid.forward_merge (f : Rigid A) (h : Fin C.size) (hh : h ∈ merges A) :
    ∃ k ∈ (direct A)ᶜ, Feeds C h k := by
  obtain ⟨g,hg,s,hs,ne⟩ := one_lt_card.mp (mem_filter.mp hh).2
  obtain ⟨dg,eg⟩ := mem_filter.mp hg
  obtain ⟨ds,es⟩ := mem_filter.mp hs
  obtain ⟨i,a,ei⟩ := mem_direct.mp dg
  obtain ⟨j,d,ej⟩ := mem_direct.mp ds
  have u : Merge A i j g s h := ⟨f,a,d,ei,ej,ne,eg,es⟩
  obtain ⟨k,e⟩ := u.open_h.next f.normal
  refine ⟨k,mem_compl.mpr ?_,e⟩
  intro hk
  obtain ⟨z,b,ez⟩ := mem_direct.mp hk
  exact f.no_private b ez e (u.unique e) u.open_h

lemma Frame.slot_lower (f : Frame A) :
    (direct A).card ≤ (direct A)ᶜ.card + (merges A).card := by
  refine (occupy _ _ f.forward).trans ?_
  calc
    _ ≤ ∑ k ∈ (direct A)ᶜ, (1 + if 1 < (slots C (direct A) k).card then 1 else 0) :=
      sum_le_sum fun k _ => by
        have := slot_bound (C:=C) (direct A) k
        split <;> omega
    _ = _ := by simp [sum_add_distrib,merges]

lemma Rigid.slot_upper (f : Rigid A) :
    (direct A).card + (merges A).card ≤ 2*(direct A)ᶜ.card := by
  have hd : Disjoint (direct A) (merges A) :=
    disjoint_left.mpr fun _ hg hm => mem_compl.mp (mem_filter.mp hm).1 hg
  rw [← card_union_of_disjoint hd]
  have hu (g) (hg : g ∈ direct A ∪ merges A) : ∃ k ∈ (direct A)ᶜ, Feeds C g k :=
    (mem_union.mp hg).elim (f.forward _) (f.forward_merge _)
  exact (occupy _ _ hu).trans ((sum_le_sum fun k _ => slot_bound _ k).trans_eq
    (by simp [mul_comm]))

theorem Rigid.structure_bound (f : Rigid A) :
    10*(labels A).card ≤ 3*C.size := by
  have := f.reader_count
  have := f.slot_lower
  have := f.slot_upper
  have hh := card_add_card_compl (direct A)
  rw [Fintype.card_fin] at hh
  omega

end QGCT.Quantum.Surplus
