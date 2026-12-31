module

public import QGCT.Quantum.TideValid

/-!
# Packing disjoint regions and ordering their exposed readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

variable {L M : Finset (D.PairedCut k e)}

def savings (L : Finset (D.PairedCut k e)) := L.biUnion gains

def footprint (L : Finset (D.PairedCut k e)) := L.biUnion cover

def stamp (a : D.PairedCut k e) := a.outer.val

lemma slot_card (L : Finset (D.PairedCut k e)) :
    (rawSet L).card + (footprint L).card ≤ (e+6)*L.card := by
  apply (Nat.add_le_add card_biUnion_le card_biUnion_le).trans
  rw [← sum_add_distrib]
  have h (a : D.PairedCut k e) (_ : a ∈ L) : a.labels.card + a.cover.card ≤ e+6 := by
    have h₁ : a.labels.card ≤ 2 := card_le_two
    have h₂ : a.cover.card ≤ a.region.card + 1 := card_insert_le _ _
    have := a.area
    omega
  exact (sum_le_sum h).trans_eq (by simp [mul_comm])

namespace Packed

variable (p : Packed L)
include p

lemma mono (h : M ⊆ L) : Packed M := fun _ ha _ hb ne => p (h ha) (h hb) ne

omit p in
lemma news (h : Disjoint a.labels (rawSet L)) : a.pivot ∉ pivots L := by
  intro hi
  exact disjoint_left.mp h a.pivot_mem (pivot_sub hi)

lemma grow (h : Disjoint a.labels (rawSet L)) (h' : Disjoint a.cover (footprint L)) :
    Packed (insert a L) := by
  have hs (b) (hb : b ∈ L) : Disjoint a.labels b.labels ∧ Disjoint a.cover b.cover :=
    ⟨h.mono_right (fun _ e => mem_biUnion.mpr ⟨b,hb,e⟩),
      h'.mono_right (fun _ e => mem_biUnion.mpr ⟨b,hb,e⟩)⟩
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|hu'
  · exact hs _ ((mem_insert.mp hv).resolve_left ne.symm)
  rcases mem_insert.mp hv with rfl|hv'
  · exact ⟨(hs _ hu').1.symm,(hs _ hu').2.symm⟩
  exact p hu' hv' ne

lemma disjoint : Set.PairwiseDisjoint (L : Set (D.PairedCut k e)) gains :=
  fun a ha b hb ne => (p ha hb ne).2.mono a.gains_sub b.gains_sub

lemma chooses : Set.InjOn pivot (L : Set (D.PairedCut k e)) :=
  fun a ha b hb he => p.label_unique ha hb a.pivot_mem (he.symm ▸ b.pivot_mem)

lemma controls : Set.InjOn mate (L : Set (D.PairedCut k e)) :=
  fun a ha b hb he => p.label_unique ha hb a.mate_mem (he.symm ▸ b.mate_mem)

lemma anchors : Set.InjOn stamp (L : Set (D.PairedCut k e)) := by
  intro a ha b hb he
  have h : a.outer = b.outer := Fin.ext he
  exact p.site_unique ha hb a.outer_mem (h.symm ▸ b.outer_mem)

lemma size : (pivots L).card = L.card := card_image_of_injOn p.chooses

lemma used : (mates L).card = L.card := card_image_of_injOn p.controls

lemma granted : (savings L).card = 4*L.card := by
  rw [savings,card_biUnion p.disjoint]
  simp [gains,show ∀ a : D.PairedCut k e, ({a.outer,a.first,a.second,a.tail} : Finset _).card = 4
    from fun a => a.four,mul_comm]

lemma divide (r : ℕ) (hr : r ≤ L.card) :
    ∃ T M : Finset (D.PairedCut k e), T ⊆ L ∧ M ⊆ L ∧ Disjoint T M ∧
      (pivots M).card = r ∧ L.card = T.card+r ∧
      ∀ a ∈ T, ∀ b ∈ M, a.stamp < b.stamp := by
  obtain ⟨T,ht,hv,h⟩ := Bridge.ordered_cut L stamp p.anchors (L.card-r) (Nat.sub_le _ _)
  have := card_sdiff_add_card_eq_card ht
  exact ⟨T,L \ T,ht,sdiff_subset,disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2,
    (p.mono sdiff_subset).size.trans (by omega),by omega,h⟩

end Packed

end PairedCut

end QGCT.Quantum.Residual.Frame
