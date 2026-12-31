module

public import QGCT.Quantum.PivotalSlots

/-!
# A price for each incidence at the boundary

Two additional readers allow weight two per incidence. A scarce
label needs ten. If it meets another label at an entering gate, then
that label has price two or the gate reads two raw omitted inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Pivotal

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {i j l u : Fin (m*m)}
  {g h r s d t : Fin C.size} {w : Wire (m*m) C.size}

variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

def weight (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) :=
  if i ∈ duplicate A then 2 else if i ∈ scarce A then 10 else 6

lemma weight_le : weight A i ≤ 10 := by unfold weight; split_ifs <;> decide
lemma light (h : i ∉ scarce A) : weight A i ≤ 6 := by
  simp only [weight,ite_eq_right h]
  split <;> decide

lemma scarce_info (h : i ∈ scarce A) : i ∈ omitted A ∧ i ∉ refund A :=
  mem_sdiff.mp (mem_filter.mp h).1

include f hm hc in
lemma low_cost (hi : i ∈ omitted A) (hw : w ∈ layer A 1) (he : Tags A i w) :
    10 ≤ (incidences A w).card * weight A i +
      4*(if i ∈ refund A then 1 else 0)+4*(if i ∈ duplicate A then 1 else 0) := by
  have ho := occurs hw
  by_cases hd : i ∈ duplicate A
  · simp only [weight,ite_eq_left hd,ite_eq_left (duplicate_refund f hd)]
    omega
  by_cases hr : i ∈ refund A
  · have hs : i ∉ scarce A := fun h => (scarce_info h).2 hr
    simp only [weight,ite_eq_right hd,ite_eq_left hr,ite_eq_right hs]
    omega
  by_cases hs : i ∈ scarce A
  · simp only [weight,ite_eq_right hd,ite_eq_right hr,ite_eq_left hs]
    omega
  have hne : (incidences A w).card ≠ 1 := by
    intro h
    rw [raw hm hc f hi he hr] at h
    exact hs (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hr⟩,h⟩)
  simp only [weight,ite_eq_right hd,ite_eq_right hr,ite_eq_right hs]
  omega

include f hm hc in
lemma lonely (h : i ∈ scarce A) (he : Tags A i w) (hw : Wire.gate g ∈ incoming A)
    (hp : w ∈ parents C (.gate g)) : Lone A i g := by
  obtain ⟨hi,hn⟩ := scarce_info h
  rw [raw hm hc f hi he hn] at hp
  obtain ⟨z,hz⟩ := card_eq_one.mp (mem_filter.mp h).2
  have eq : Wire.gate g = z :=
    mem_singleton.mp (hz ▸ (show Wire.gate g ∈ incidences A (.input i)
      from mem_filter.mpr ⟨hw,hp⟩))
  exact ⟨hi,hn,hz.trans (congrArg singleton eq.symm)⟩

include f hm hc in
lemma other_weight (a : Lone A i g) (hj : j ∈ omitted A) (ne : j ≠ i)
    (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    weight A j ≤ 2+4*(if g ∈ crowded A then 1 else 0) := by
  have hs : j ∉ scarce A := fun h => ne (Lone.unique (lonely f hm hc h he a.entry.1 hp) hm hc f a)
  by_cases h : g ∈ crowded A
  · rw [ite_eq_left h]
    exact light hs
  rw [ite_eq_right h]
  cases w with
  | input l =>
    have eq : j = l := by
      rcases he with ⟨_,he⟩|he
      · exact he
      exact (Wire.input.inj he).symm
    subst l
    exact False.elim (h (mem_crowded.mpr ⟨i,j,a,hj,ne.symm,hp⟩))
  | gate d =>
    rcases he with ⟨_,he⟩|he
    · rw [Marks] at he
      rw [weight,ite_eq_left (multiple f hm hc a hj he.1 he.2 hp)]
    contradiction

lemma crowded_bound (A : Finset (Gain C (arcInputs m))) :
    (crowded A).card + (narrow A).card ≤ (incoming A).card := by
  let U := (crowded A).image (Wire.gate (inputCount:=m*m))
  have hs : U ⊆ incoming A \ narrow A := by
    intro w hw
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
    obtain ⟨i,_,a,_⟩ := mem_crowded.mp hg
    exact mem_sdiff.mpr ⟨a.entry.1,fun h => (mem_filter.mp h).2 i a.entry.2⟩
  have := card_le_card hs
  unfold U at this
  rw [card_image_of_injective _ (fun _ _ h => Wire.gate.inj h)] at this
  exact (Nat.add_le_add_right this _).trans_eq (card_sdiff_add_card_eq_card (narrow_sub A))

end QGCT.Quantum.Pivotal
