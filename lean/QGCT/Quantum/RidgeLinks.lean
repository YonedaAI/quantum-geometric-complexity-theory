module

public import QGCT.Quantum.RidgePack
public import QGCT.Quantum.CrestPerimeter

/-!
# Inputs with a common predecessor at both readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h u v : Fin C.size} {Y : Finset (Fin C.size)} {e : ℕ}
    {U V L : Finset (Fin C.size)} {W : Finset (Fin C.size)}

open scoped Classical

/-- The two direct readers of a control both have the same additional
operand, a clear gate in V. -/
def outgoing (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y V : Finset (Fin C.size)) :=
  (D.doubles k X Y).filter fun i => ∃ v ∈ V, D.Clear Y v ∧
    D.readers (.input i) ⊆ D.exits v

def incoming (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U : Finset (Fin C.size)) :=
  D.origins k X Y U ∩ D.outgoing k X Y univ

lemma outgoing_sub : D.outgoing k X Y V ⊆ D.doubles k X Y := filter_subset _ _

lemma outgoing_mono (h : V ⊆ W) : D.outgoing k X Y V ⊆ D.outgoing k X Y W := by
  intro i hi
  obtain ⟨hi,g,hg,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,g,h hg,he⟩

lemma Regular.link_unique (a : D.Regular k P X Y)
    (hi : i ∈ D.doubles k X Y)
    (hv : D.readers (.input i) ⊆ D.exits v) (hu : D.readers (.input i) ⊆ D.exits u) :
    v = u := by
  have hs := (mem_sdiff.mp hi).1
  obtain ⟨g,hg⟩ := a.receives hs
  obtain ⟨_,h⟩ := a.toRules.two (safe_reader hs hg).clear.mass hg (hv hg) (by simp)
  have ht := feeds (hu hg)
  simpa [h.deps,eq_comm] using ht

lemma Regular.outgoing_split (a : D.Regular k P X Y) (h : W ⊆ V) :
    (D.outgoing k X Y W).card + (D.outgoing k X Y (V \ W)).card ≤
      (D.outgoing k X Y V).card := by
  have hd : Disjoint (D.outgoing k X Y W) (D.outgoing k X Y (V \ W)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hi,g,hg,_,he⟩ := mem_filter.mp hi
    obtain ⟨_,u,hu,_,hh⟩ := mem_filter.mp hj
    exact (mem_sdiff.mp hu).2 (a.link_unique hi he hh ▸ hg)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (outgoing_mono h) (outgoing_mono sdiff_subset))

lemma incoming_split (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U L : Finset (Fin C.size)) :
    (D.incoming k X Y U).card ≤
      (D.incoming k X Y L).card + (D.incoming k X Y (U \ L)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨ht,he⟩ := mem_inter.mp hi
  obtain ⟨hi,g,hg,h⟩ := mem_filter.mp ht
  by_cases e : g ∈ L
  · exact mem_union_left _ (mem_inter.mpr ⟨origin hi e h,he⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨origin hi (mem_sdiff.mpr ⟨hg,e⟩) h,he⟩)

lemma Basin.inputs (a : D.Basin k P X Y U V) : (D.origins k X Y U).card = U.card := by
  rcases eq_empty_or_nonempty U with h|h
  · simp [h,origins]
  exact a.origin_card h

lemma Basin.balance (a : D.Basin k P X Y U V) :
    U.card + (D.outgoing k X Y V).card ≤
      (D.doubles k X Y).card + (D.incoming k X Y U).card := by
  have h₁ := card_union_add_card_inter (D.origins k X Y U) (D.outgoing k X Y univ)
  have h₂ := card_le_card (union_subset (Basin.origins_sub (U:=U)) outgoing_sub :
    D.origins k X Y U ∪ D.outgoing k X Y univ ⊆ D.doubles k X Y)
  have h₃ := card_le_card (outgoing_mono (subset_univ V) :
    D.outgoing k X Y V ⊆ D.outgoing k X Y univ)
  rw [a.inputs] at h₁
  unfold incoming
  omega

end QGCT.Quantum.Residual.Frame
