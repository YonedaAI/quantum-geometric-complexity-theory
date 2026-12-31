module

public import QGCT.Quantum.ResidualOccupy

/-!
# Charging the single readers as well as both layers of double readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

def contacts (D : Frame C A π) (Z : Finset (Fin C.size)) (g : Fin C.size) :=
  Z.filter fun q => Wire.gate q ∈ (D.form g).deps

lemma contacts_size (D : Frame C A π) (Z : Finset (Fin C.size)) (g : Fin C.size) :
    (D.contacts Z g).card ≤ 2 :=
  (card_le_card_of_injOn Wire.gate (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Wire.gate.inj h)).trans (D.form g).card_deps

def merges (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  (D.rest k X Y).filter fun g => 1 < (D.contacts (D.frontline k X Y) g).card

namespace Regular

variable (a : D.Regular k P X Y)

include a

lemma intersections : (D.frontline k X Y).card ≤
    (D.rest k X Y).card+(D.merges k X Y).card := by
  let F := D.frontline k X Y
  let R := D.rest k X Y
  have hs : F ⊆ R.biUnion (D.contacts F) := by
    intro g hg
    obtain ⟨q,hq,he⟩ := a.directs hg
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hg,he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ g ∈ R, (1 + if 1 < (D.contacts F g).card then 1 else 0) :=
      sum_le_sum fun g _ => by have := D.contacts_size F g; split <;> omega
    _ = _ := by simp [sum_add_distrib,merges,R,F]

lemma slots : (D.frontline k X Y).card+(D.merges k X Y).card+(D.singles k X Y).card ≤
    2*(D.rest k X Y).card := by
  let F := D.frontline k X Y
  let R := D.rest k X Y
  let M := D.merges k X Y
  let S := D.singles k X Y
  have h₁ : Disjoint F M :=
    disjoint_left.mpr fun _ hg hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hg
  have h₂ : Disjoint ((F ∪ M).image (Wire.gate : Fin C.size → Wire n C.size))
      (S.image Wire.input) := by
    apply disjoint_left.mpr
    intro w hw hu
    obtain ⟨_,_,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,e⟩ := mem_image.mp hu
    cases e
  have h₃ : (F ∪ M).image Wire.gate ∪ S.image Wire.input ⊆
      R.biUnion (fun g => (D.form g).deps) := by
    apply union_subset
    · apply image_subset_iff.mpr
      intro q hq
      apply mem_biUnion.mpr
      rcases mem_union.mp hq with h|h
      · exact a.directs h
      obtain ⟨hr,hc⟩ := mem_filter.mp h
      obtain ⟨g,hg,r,hr',ne⟩ := one_lt_card.mp hc
      obtain ⟨hg,he⟩ := mem_filter.mp hg
      obtain ⟨hr',he'⟩ := mem_filter.mp hr'
      exact a.merged hr hg hr' ne he he'
    exact image_subset_iff.mpr fun _ h => mem_biUnion.mpr (a.enters h)
  have h := card_le_card h₃
  have h₄ : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
    fun _ _ e => Wire.gate.inj e
  have h₅ : Function.Injective (Wire.input : Fin n → Wire n C.size) :=
    fun _ _ e => Wire.input.inj e
  rw [card_union_of_disjoint h₂,card_image_of_injective _ h₄,
    card_image_of_injective _ h₅,card_union_of_disjoint h₁] at h
  rw [mul_comm]
  exact h.trans (Scope.Masking.Anchors.union_cost fun g _ => (D.form g).card_deps)

theorem structural :
    10*(D.selected k X Y).card ≤ 3*D.live.card + 9*(D.singles k X Y).card := by
  have h₁ : (D.doubles k X Y).card + (D.singles k X Y).card = (D.selected k X Y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₂ : (D.rest k X Y).card + (D.frontline k X Y).card = D.live.card :=
    card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  have := a.double_count
  have := a.intersections
  have := a.slots
  omega

end Regular

end Frame

end QGCT.Quantum.Residual
