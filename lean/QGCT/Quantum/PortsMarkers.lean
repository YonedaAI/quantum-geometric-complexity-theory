module

public import QGCT.Quantum.PortsSelection
public import QGCT.Quantum.BriefRatio

/-!
# At most one omitted input per wire in the first layer

Mark an omitted input by its own wire if it already lies in the first
layer. Otherwise the input has two open steps and can be marked by a
reader in that layer. Distinct omitted inputs receive distinct marks.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

open QGCT.BooleanSemantics QGCT.Quantum.Frontier

variable {m : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j : Fin (m*m)} {w : Wire (m*m) C.size}

def rest (A : Finset (Gain C (arcInputs m))) :=
  arcInputs m \ (selected A ∪ Bridge.singles C ∪ used A ∪ Brief.fused C (arcInputs m) 3)

lemma remaining (hi : i ∈ rest A) : i ∈ arcInputs m ∧ i ∉ selected A ∧
    i ∉ Bridge.singles C ∧ i ∉ used A ∧ ¬ Brief.Fused C (arcInputs m) 3 i := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  simp only [mem_union,Brief.mem_fused,h,true_and,not_or] at h'
  tauto

lemma nearby (hi : i ∈ rest A) : Wire.input i ∈ layer A 2 := by
  by_contra he
  obtain ⟨h,hs,hn,hu,hf⟩ := remaining hi
  rcases mem_union.mp (split_off h hu (safe_input hu he) (Or.inr hf)) with hl | hb
  · exact hs (mem_selected.mpr (Or.inl (mem_labels.mp hl)))
  exact hn hb

lemma stem (hi : i ∈ rest A) (h : Wire.input i ∉ layer A 1) : Stem A i := by
  obtain ⟨h₀,_,hn,hu,_⟩ := remaining hi
  refine ⟨h₀,hu,safe_input hu h,?_⟩
  by_contra! he
  refine hn (mem_filter.mpr ⟨h₀,?_⟩)
  intro p q hp hq
  have hp' := slot_in (C:=C) p
  have hq' := slot_in (C:=C) q
  rw [hp] at hp'
  rw [hq] at hq'
  exact Classical.byContradiction fun h => he _ _ h hp' hq'

def Marks (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) :
    Wire (m*m) C.size → Prop
  | .input j => i = j
  | .gate g => Stem A i ∧ Reads C i g

lemma marker (hi : i ∈ rest A) : ∃ w ∈ layer A 1, Marks A i w := by
  by_cases h : Wire.input i ∈ layer A 1
  · exact ⟨_,h,rfl⟩
  obtain ⟨w,hw,hp⟩ := mem_biUnion.mp (nearby hi)
  cases w with
  | input j =>
    rw [parents,mem_singleton] at hp
    exact ⟨_,hw,Wire.input.inj hp⟩
  | gate g => exact ⟨_,hw,stem hi h,hp⟩

lemma one_mark (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (a : Frame A) (hi : i ∈ rest A) (hj : j ∈ rest A)
    (ei : Marks A i w) (ej : Marks A j w) : i = j := by
  cases w with
  | input l => exact Eq.trans ei (Eq.symm ej)
  | gate g =>
    rw [Marks] at ei ej
    exact no_second_loss hc (hamiltonian_resilient (by omega)) a ei.1 ej.1
      (remaining hi).2.1 (remaining hj).2.1 ei.2 ej.2

theorem marker_count (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (a : Frame A) :
    (rest A).card ≤ (layer A 1).card := by
  choose f hf he using fun i : ↥(rest A) => marker i.property
  have hi : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact one_mark hm hc a i.property j.property (he i) (h.symm ▸ he j)
  have hs : univ.image f ⊆ layer A 1 := image_subset_iff.mpr fun i _ => hf i
  simpa [card_image_of_injective _ hi] using card_le_card hs

theorem coverage (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (a : Frame A) :
    m*(m-1) ≤ (selected A).card+(Bridge.singles C).card+(used A).card+
      2*(externalWires A).card+2*(leftovers A).card+8*m+12 := by
  let S := selected A ∪ Bridge.singles C
  let T := Brief.fused C (arcInputs m) 3
  have he : (arcInputs m).card ≤ (rest A).card+(S ∪ used A ∪ T).card :=
    card_le_card_sdiff_add_card
  rw [card_arcInputs] at he
  have hb : S.card ≤ (selected A).card+(Bridge.singles C).card := card_union_le _ _
  have ht : T.card ≤ 8*m+2^3 := Brief.hamiltonian_fused hm hc 3
  have := card_union_le S (used A)
  have := card_union_le (S ∪ used A) T
  have := marker_count hm hc a
  have := layer_count A 1
  have := incoming_count A
  omega

end QGCT.Quantum.Ports
