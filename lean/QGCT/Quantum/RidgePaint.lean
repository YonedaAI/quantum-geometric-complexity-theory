module

public import QGCT.Quantum.RidgeCollision

/-!
# Paying for a fixed interior and its outgoing contacts
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h v : Fin C.size} {p : Wire n C.size}
    {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {U V : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- The labels in S, when set to b, force every internal gate to b.
The assignment can use fewer labels than there are leaves. -/
structure Coated (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (S T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) : Prop extends D.Halo k P X Y T U V F where
  chosen : S ⊆ T
  nonempty : S.Nonempty
  assigned : ∀ v ∈ V, D.FixedAt (8*P) S b 2 (.gate v) b

structure Painted (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (S T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) : Prop extends D.Fringe k P X Y T U V F,
      D.Coated k P X Y S T b U V F

namespace Coated

variable (a : D.Coated k P X Y S T b U V F)

include a

lemma selected : S ⊆ D.doubles k X Y := a.chosen.trans a.targets

lemma enter (hg : g ∈ V) : g ∈ D.paid (8*P) Y S b :=
  (Saved.fixed (a.assigned _ hg) (by decide)).mem (a.clear hg)

lemma boundary (hg : g ∈ F) : g ∈ D.paid (8*P) Y S b := by
  obtain ⟨v,hv,he⟩ := a.from_inside hg
  exact a.grade.earn (safe_front (a.fresh hg)).clear he (a.assigned _ hv) (by decide)

lemma away (hg : g ∈ D.rest k X Y \ V) (he : g ∈ D.paid (8*P) Y S b) :
    g ∈ Quad.extra D P Y S b V F := by
  refine mem_sdiff.mpr ⟨he,notMem_union.mpr ⟨?_,(mem_sdiff.mp hg).2⟩⟩
  exact fun h => (mem_sdiff.mp (mem_sdiff.mp hg).1).2
    (union_subset (marked_front a.selected) a.fresh h)

lemma sink_fixed (hg : g ∈ F) (hn : g ∈ D.marks S ∨ ∃ i p, D.Pair g b (.input i) p) :
    D.FixedAt (8*P) S b 3 (.gate g) b := by
  obtain ⟨i,hi,c,v,hv,hp⟩ := a.gate_rule hg
  rcases hn with hn|⟨_,_,h⟩
  · obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hn
    have hh := independent.single a.toRegular.independent (a.selected hj) hi hr hp.left
    exact hp.constant a.grade (D.raw (8*P) b (hh ▸ hj)) (a.assigned _ hv)
  rw [hp.bit h] at hp
  exact hp.swap.force a.grade (a.assigned _ hv)

end Coated

namespace Painted

variable (a : D.Painted k P X Y S T b U V F)

include a

lemma small : (D.paid (8*P) Y S b).card < 4*S.card := by
  have hs := (card_le_card a.chosen).trans_eq a.size
  have ht : S ⊆ D.active := fun _ h => active_selected (mem_sdiff.mp (a.selected h)).1
  have hx : Disjoint X S :=
    disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.selected h)).1
  have h : (D.paid (8*P) Y S b).card + (∅ : Finset (Fin C.size)).card < 4*S.card := by
    apply a.wide.priced_large (z:=fun _ => b) ht hx (hs.trans (by decide)) _ (by simp) (disjoint_empty_right _)
      (layers_empty D _ _) a.nonempty
    intro g hg
    have hm := (mem_filter.mp hg).1
    have hn := (mem_filter.mp hg).2
    exact ⟨⟨hm,hn.1⟩,hn.2.facile le_rfl (fun _ _ => rfl) (by simp) (D.mass_live hm)⟩
  simpa using h

lemma pressure :
    (Quad.extra D P Y S b V F).card + F.card + 4 < 2*S.card + (F ∩ D.marks S).card := by
  have h₁ : D.marks S ∪ F ∪ V ⊆ D.paid (8*P) Y S b :=
    union_subset (union_subset (a.grade.marks_paid a.selected b)
      (fun _ h => a.boundary h)) (fun _ h => a.enter h)
  have h₂ : Disjoint (D.marks S ∪ F) V := disjoint_right.mpr fun _ h he =>
    a.below_clear h ((union_subset (marked_front a.selected) a.fresh) he)
  have h₃ := card_sdiff_add_card_eq_card h₁
  rw [card_union_of_disjoint h₂,a.four] at h₃
  have h₄ := card_union_add_card_inter F (D.marks S)
  rw [union_comm] at h₄
  have := independent.count a.toRegular.independent a.selected
  have := a.small
  unfold Quad.extra
  omega

lemma returns : (F ∩ D.marks S).card ≤ 5 := by
  have h : F ∩ D.marks S ⊆ D.marks T \ U := by
    intro g hg
    obtain ⟨hg,hh⟩ := mem_inter.mp hg
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hh
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,a.chosen hi,he⟩,a.outside_inputs hg⟩
  exact (card_le_card h).trans (by rw [card_sdiff_of_subset a.marks,a.leaf_count,a.five])

end Painted

end QGCT.Quantum.Residual.Frame
