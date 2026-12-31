module

public import QGCT.Quantum.ContourTrial
public import QGCT.Quantum.BridgeCluster

/-!
# Counting disjoint trials and ordering their markers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace Trial

variable {a b : D.Trial k K e} {L M : Finset (D.Trial k K e)}

lemma assigned_sub (L : Finset (D.Trial k K e)) : assigned L ⊆ footprint L :=
  biUnion_mono fun a _ => a.chosen

lemma slot_card (L : Finset (D.Trial k K e)) :
    (footprint L).card + (savings L).card ≤ e*L.card := by
  apply (Nat.add_le_add card_biUnion_le card_biUnion_le).trans
  rw [← sum_add_distrib]
  exact (sum_le_sum (s:=L) fun a _ => a.cost).trans_eq (by simp [mul_comm])

namespace Packed

variable (p : Packed L)
include p

lemma mono (h : M ⊆ L) : Packed M := fun _ ha _ hb ne => p (h ha) (h hb) ne

omit p in
lemma news (h : Disjoint a.labels (footprint L)) : a.pivot ∉ keys L := by
  intro hi
  obtain ⟨b,hb,e⟩ := mem_image.mp hi
  exact disjoint_left.mp h a.focus (mem_biUnion.mpr ⟨b,hb,e ▸ b.focus⟩)

lemma grow (h : Disjoint a.labels (footprint L)) (h' : Disjoint a.gains (savings L)) :
    Packed (insert a L) := by
  have hs (b) (hb : b ∈ L) : Separate a b := ⟨h.mono_right (fun _ e =>
    mem_biUnion.mpr ⟨b,hb,e⟩),h'.mono_right (fun _ e => mem_biUnion.mpr ⟨b,hb,e⟩)⟩
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|hu'
  · exact hs _ ((mem_insert.mp hv).resolve_left ne.symm)
  rcases mem_insert.mp hv with rfl|hv'
  · exact ⟨(hs _ hu').1.symm,(hs _ hu').2.symm⟩
  exact p hu' hv' ne

lemma disjoint : Set.PairwiseDisjoint ((L : Set (D.Trial k K e))) gains :=
  fun _ ha _ hb ne => (p ha hb ne).2

lemma pivots : Set.InjOn pivot (L : Set (D.Trial k K e)) := by
  intro a ha b hb he
  by_contra ne
  exact disjoint_left.mp (p ha hb ne).1 a.focus (he.symm ▸ b.focus)

lemma anchors : Set.InjOn stamp (L : Set (D.Trial k K e)) := by
  intro a ha b hb he
  by_contra ne
  have h : D.marker a.pivot = D.marker b.pivot := Fin.ext he
  exact disjoint_left.mp (p ha hb ne).2 a.anchor (h.symm ▸ b.anchor)

lemma size : (keys L).card = L.card := card_image_of_injOn p.pivots

lemma used : 4*(assigned L).card ≤ (savings L).card := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum,savings,card_biUnion p.disjoint]
  exact sum_le_sum fun a _ => a.rate

lemma granted : L.card ≤ (savings L).card := by
  rw [← card_image_of_injOn p.anchors]
  exact card_le_card (show L.image stamp ⊆ (savings L).image Fin.val by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨a,ha,a.anchor⟩)) |>.trans card_image_le

lemma divide (r : ℕ) (hr : r ≤ L.card) :
    ∃ T M : Finset (D.Trial k K e), T ⊆ L ∧ M ⊆ L ∧ Disjoint T M ∧
      (keys M).card = r ∧ L.card = T.card+r ∧
      ∀ a ∈ T, ∀ b ∈ M, a.stamp < b.stamp := by
  obtain ⟨T,ht,hv,h⟩ := Bridge.ordered_cut L stamp p.anchors (L.card-r) (Nat.sub_le _ _)
  have := card_sdiff_add_card_eq_card ht
  exact ⟨T,L \ T,ht,sdiff_subset,disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2,
    (p.mono sdiff_subset).size.trans (by omega),by omega,h⟩

end Packed

end Trial

end QGCT.Quantum.Residual.Frame
