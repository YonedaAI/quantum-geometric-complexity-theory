module

public import QGCT.Quantum.CrestBonus

/-!
# A bounded set of readers covers scarce operands
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h v : Fin C.size} {p w : Wire n C.size}
    {b : Bool} {Y H : Finset (Fin C.size)} {S T : Finset (Fin n)} {f : Form (Wire n C.size)}
    {U : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

lemma doubles_sub (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.doubles k S U ⊆ D.doubles k X Y := by
  intro i hi
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨selected_sub hx hy hs,fun h =>
    hn (mem_filter.mpr ⟨hs,(mem_filter.mp h).2⟩)⟩

def keys (D : Frame C A π) (k : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :
    Finset (Wire n C.size) :=
  ((D.active \ D.doubles k X Y) ∪ Aᶜ).image Wire.input ∪
    (D.waste ∪ Y).image Wire.gate

lemma keys_card (D : Frame C A π) (k : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :
    (D.keys k X Y).card ≤ (D.singles k X Y).card + (D.costly k).card +
      973*(D.pressure X Y+1) + Aᶜ.card := by
  unfold keys
  refine (card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans (card_union_le _ _))
      (card_image_le.trans (card_union_le _ _))).trans ?_)
  have h₁ := D.selected_count k X Y
  have hs : D.doubles k X Y ⊆ D.active := fun _ h => active_selected (mem_sdiff.mp h).1
  have h₂ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [card_sdiff_of_subset hs]
  unfold pressure at *
  omega

theorem assigned_readers (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    ∃ W : Finset (Fin C.size), W.card ≤ (D.keys k X Y).card ∧
      ∀ w ∈ D.keys k X Y, ∀ g ∈ D.readers w, g ∈ D.mass → g ∉ Y →
        ∃ v ∈ W, v ∈ D.readers w ∧ v ∈ D.mass ∧ v ∉ Y := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  have pick (w : Wire n C.size) : ∃ v, ∀ g ∈ D.readers w, g ∈ D.mass → g ∉ Y →
      v ∈ D.readers w ∧ v ∈ D.mass ∧ v ∉ Y := by
    by_cases h : ∃ v ∈ D.readers w, v ∈ D.mass ∧ v ∉ Y
    · obtain ⟨v,hv,hm,hn⟩ := h
      exact ⟨v,fun _ _ _ _ => ⟨hv,hm,hn⟩⟩
    exact ⟨D.out,fun _ hu hm hn => (h ⟨_,hu,hm,hn⟩).elim⟩
  choose f hf using pick
  exact ⟨_,card_image_le (f:=f),fun w hw _ hg hm hn =>
    ⟨_,mem_image_of_mem _ hw,hf w _ hg hm hn⟩⟩

lemma bonus_set (a : D.Rules P X Y) (k : ℕ) :
    ∃ W : Finset (Fin C.size), W.card ≤ (D.keys k X Y).card ∧
      ∀ {w p H T b}, D.OuterWire k X Y H w → Disjoint (Y ∪ W) H →
        T.card ≤ 6 → D.Holds P T b 28 (fun x => traceAt C x p = traceAt C x w) →
        ∃ v ∉ Y, v ∉ H ∧ D.Promise P T (fun _ => b) b p v := by
  obtain ⟨W,hW,hw⟩ := D.assigned_readers k X Y
  refine ⟨W,hW,?_⟩
  intro w p H T b ha hd ht he
  by_cases hh : w ∈ D.keys k X Y
  · obtain ⟨g,hg,hr,hm⟩ := ha.1
    obtain ⟨v,hv,hv',hm',hn⟩ := hw w hh g hr hm
      (disjoint_right.mp (hd.mono_left subset_union_left) hg)
    exact ⟨v,hn,disjoint_left.mp hd (mem_union_right _ hv),a.bonus hm' hv' ht he⟩
  cases w with
  | input i => exact (hh (mem_union_left _ (mem_image_of_mem _ (ha.2.2 _ rfl)))).elim
  | gate v =>
    have hv : v ∉ D.waste ∪ Y := fun h =>
      hh (mem_union_right _ (mem_image_of_mem _ h))
    obtain ⟨hl,hv'⟩ := ha.2.1 _ rfl
    exact ⟨v,(notMem_union.mp hv).2,hv',.gate (by
      by_contra hn
      exact (notMem_union.mp hv).1 (mem_sdiff.mpr ⟨hl,hn⟩)) ht he⟩

end QGCT.Quantum.Residual.Frame
