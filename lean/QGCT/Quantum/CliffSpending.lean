module

public import QGCT.Quantum.CliffShade

/-!
# The paid gates of a single color region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q : Fin C.size} {p : Wire n C.size}
    {b : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {U V L M : Finset (Fin C.size)} {B : Finset (Fin C.size)}

open scoped Classical

variable {x : BitString n} {F : Finset (Fin C.size)}

namespace Shade

variable (a : D.Shade k P X Y T U V F S b L M B)

include a

lemma selected : S ⊆ D.doubles k X Y := a.chosen.trans a.targets

lemma touched (g : Fin C.size) (hg : g ∈ L ∪ M) : S.Nonempty := by
  obtain ⟨r,hr,_⟩ := a.reaches _ hg
  obtain ⟨i,hi,_⟩ := a.value _ hr
  exact ⟨_,hi⟩

lemma reads : L ⊆ D.marks S := by
  intro g hg
  obtain ⟨i,hi,_,hp⟩ := a.value _ hg
  exact mem_biUnion.mpr ⟨_,hi,hp.left⟩

lemma marked (hg : g ∈ U) (he : g ∈ D.marks S) : g ∈ L := by
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp he
  obtain ⟨q,hq,_,hp⟩ := a.polarity _ hi
  exact (a.unique_leaf _ (a.selected hi) _ hg _ (a.leaves hq) hr hp.left).symm ▸ hq

lemma price_leaf (hg : g ∈ L) (px : π x) (hx : Fixed x D.z (D.context g))
    (ht : Fixed x (fun _ => b) S) : sig C g x = b := by
  obtain ⟨i,hi,_,hp⟩ := a.value _ hg
  have h : traceAt C x (.input i) = b := ht _ hi
  rw [hp.equation px hx,h,merge_forces]

lemma priced (g : Fin C.size) (hg : g ∈ L ∪ M) : D.FixedAt (8*P) S b 2 (.gate g) b := by
  apply a.pinned
  intro x px hx ht
  exact a.derives _ hg x px hx (fun _ h _ => a.price_leaf h px
    (hx _ (mem_union_left _ (a.leaves h))) ht)

lemma card_bound : S.card ≤ L.card := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f hf p hp using a.polarity
  apply card_le_card_of_injOn f (fun _ h => hf _ h)
  intro i hi j hj e
  exact independent.single a.toRegular.independent (a.selected hi) (a.selected hj)
    (hp _ hi).left (e.symm ▸ (hp _ hj).left)

lemma front (hg : g ∈ D.marks S ∪ B) : g ∈ D.frontline k X Y :=
  union_subset (marked_front a.selected) (a.outer.trans a.fresh) hg

lemma fees : D.marks S ∪ B ∪ M ⊆ D.paid (8*P) Y S b := by
  refine union_subset (union_subset (a.grade.marks_paid a.selected b) ?_) ?_
  · intro q hq
    obtain ⟨g,hg,he⟩ := a.direct_use _ hq
    exact a.grade.earn (safe_front (a.fresh (a.outer hq))).clear he
      (a.priced _ (mem_union_right _ hg)) (by decide)
  intro g hg
  exact (Saved.fixed (a.priced _ (mem_union_right _ hg)) (by decide)).mem
    (a.clear (a.sites hg))

lemma cost : 2*S.card + B.card + M.card ≤
    (D.marks S ∪ B ∪ M).card + (B ∩ D.marks S).card := by
  have h₁ := card_union_add_card_inter B (D.marks S)
  rw [union_comm] at h₁
  have h₂ : Disjoint (D.marks S ∪ B) M := disjoint_left.mpr fun _ h e =>
    a.below_clear (a.sites e) (a.front h)
  rw [card_union_of_disjoint h₂]
  have := independent.count a.toRegular.independent a.selected
  omega

lemma overlap : (B ∩ D.marks S).card ≤ 1 := by
  apply le_trans _ a.returns
  refine card_le_card (inter_subset_inter a.outer ?_)
  intro g hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨_,a.chosen hi,he⟩

lemma cap (he : S.Nonempty) : (D.paid (8*P) Y S b).card < 4*S.card := by
  have hs := (card_le_card a.chosen).trans a.label_cap
  have ht : S ⊆ D.active := fun _ h => active_selected (mem_sdiff.mp (a.selected h)).1
  have hx : Disjoint X S :=
    disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.selected h)).1
  have h : (D.paid (8*P) Y S b).card + (∅ : Finset (Fin C.size)).card < 4*S.card := by
    apply a.wide.priced_large (z:=fun _ => b) ht hx hs _ (by simp) (disjoint_empty_right _)
      (layers_empty D _ _) he
    intro g hg
    have hm := (mem_filter.mp hg).1
    have hn := (mem_filter.mp hg).2
    exact ⟨⟨hm,hn.1⟩,hn.2.facile le_rfl (fun _ _ => rfl) (by simp) (D.mass_live hm)⟩
  simpa using h

lemma account (he : S.Nonempty) :
    B.card + M.card + (Quad.extra D P Y S b M B).card < 2*S.card + (B ∩ D.marks S).card := by
  have := a.cost
  have := card_sdiff_add_card_eq_card a.fees
  have := a.cap he
  unfold Quad.extra
  omega

end Shade

end QGCT.Quantum.Residual.Frame
