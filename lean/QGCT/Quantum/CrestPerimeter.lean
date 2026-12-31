module

public import QGCT.Quantum.CrestLabels

/-!
# Boundary conditions for a four-leaf component
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {U V : Finset (Fin C.size)} {t : Fin C.size}

open scoped Classical

def perimeter (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y V : Finset (Fin C.size)) :=
  D.frontline k X Y ∩ V.biUnion D.exits

namespace Small

variable (a : D.Small k P X Y U V)

include a

lemma prior (hg : g ∈ V) (he : g ∈ D.exits q) : q ∈ U ∪ V := by
  by_contra hn
  have hs : D.contacts U g ∪ D.contacts V g ⊆ D.contacts (insert q (U ∪ V)) g :=
    union_subset (filter_subset_filter _ (subset_union_left.trans (subset_insert _ _)))
      (filter_subset_filter _ (subset_union_right.trans (subset_insert _ _)))
  have ht : D.contacts U g ∪ D.contacts V g ⊂ D.contacts (insert q (U ∪ V)) g := by
    refine ⟨hs,fun h => hn ?_⟩
    rcases mem_union.mp (h (mem_filter.mpr ⟨mem_insert_self _ _,feeds he⟩)) with h|h
    · exact mem_union_left _ (mem_filter.mp h).1
    exact mem_union_right _ (mem_filter.mp h).1
  have h := (card_lt_card ht).trans_le (D.contacts_size _ _)
  have hd : Disjoint (D.contacts U g) (D.contacts V g) :=
    a.disjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [card_union_of_disjoint hd,
    a.filled _ hg] at h
  omega

lemma closes (hg : g ∈ V) : D.exits g ⊆ D.perimeter k X Y V ∪ V := by
  intro h hh
  by_cases hp : h ∈ D.frontline k X Y
  · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨_,hg,hh⟩⟩)
  exact mem_union_right _ (a.closed _ hg _ hh (mem_sdiff.mpr ⟨live_exit hh,hp⟩))

lemma end_count (hv : v ∈ V) (hm : ∀ g ∈ V, g ≤ v) (hs : D.Clear Y v) :
    2 ≤ (D.perimeter k X Y V).card :=
  (a.terminal_size hs (a.terminal hv hm)).trans
    (card_le_card fun _ h => mem_inter.mpr ⟨a.terminal hv hm h,mem_biUnion.mpr ⟨_,hv,h⟩⟩)

lemma contradiction_of_tree (he : Basin.homogeneous D V b)
    (hs : ∀ g ∈ V, D.Clear Y g)
    (hf : ∀ g ∈ V, D.FixedAt P (D.origins k X Y U) b 7 (.gate g) b)
    (hd : Disjoint (D.perimeter k X Y V) U)
    (hc : 2 ≤ (D.perimeter k X Y V).card)
    (hb : (D.perimeter k X Y V ∩ D.marks (D.origins k X Y U)).card ≤ 2)
    (hl : (D.perimeter k X Y V ∩ D.marks (D.origins k X Y U)).card = 2 →
      ∀ g ∈ D.perimeter k X Y V, ∀ i w, D.Pair g b (.input i) w → ∀ t ∈ U, t < g) :
    False := by
  have ho := a.origin_card (card_pos.mp (show 0 < U.card by rw [a.four];decide))
  refine a.no_quad ⟨a.toRegular,a.wide,Basin.origins_sub,ho.trans a.four,a.four,a.three,
    a.marked,?_,a.users,a.middle,hs,fun _ h _ e => a.prior h e,fun _ h => a.closes h,hf,?_,
    inter_subset_left,hd,hc,hb,hl⟩
  · intro g hg
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (a.marked hg)
    exact ⟨i,hi,a.leaf_color he hg (Basin.origins_sub hi) hr⟩
  exact fun _ h => mem_biUnion.mp (mem_inter.mp h).2

end Small

end QGCT.Quantum.Residual.Frame
