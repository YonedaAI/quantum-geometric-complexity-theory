module

public import QGCT.Quantum.CliffDrop

/-!
# The stronger payment when a leaf label can be omitted
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {z : BitString n} {g h q u v : Fin C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)}
    {r : Fin C.size} {B : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Dropped

variable (a : D.Dropped k P X Y T U V F S b L M B i q g)

include a

lemma cap : (D.paid (8*P) Y (S.erase i) b).card < 4*(S.erase i).card := by
  have hs : (S.erase i).card ≤ 6 :=
    (card_le_card ((erase_subset i S).trans a.chosen)).trans a.label_cap
  have ht : S.erase i ⊆ D.active := fun _ h => active_selected
    (mem_sdiff.mp (a.selected (mem_erase.mp h).2)).1
  have hx : Disjoint X (S.erase i) := disjoint_right.mpr fun _ h =>
    unassigned (mem_sdiff.mp (a.selected (mem_erase.mp h).2)).1
  have h : (D.paid (8*P) Y (S.erase i) b).card + (∅ : Finset (Fin C.size)).card <
      4*(S.erase i).card := by
    apply a.wide.priced_large (z:=fun _ => b) ht hx hs _ (by simp) (disjoint_empty_right _)
      (layers_empty D _ _) a.remains
    intro g hg
    have hm := (mem_filter.mp hg).1
    have hn := (mem_filter.mp hg).2
    exact ⟨⟨hm,hn.1⟩,hn.2.facile le_rfl (fun _ _ => rfl) (by simp) (D.mass_live hm)⟩
  simpa using h

lemma fees : insert g (D.marks (S.erase i) ∪ B ∪ M) ⊆ D.paid (8*P) Y (S.erase i) b := by
  have h (r) (hr : r ∈ L ∪ M) : r ∈ D.paid (8*P) Y (S.erase i) b :=
    (Saved.fixed (a.forced hr) (by decide)).mem
      (a.internal_clear (union_subset_union a.leaves a.sites hr))
  refine insert_subset (h _ (mem_union_left _ a.leaf))
    (union_subset (union_subset (a.grade.marks_paid ((erase_subset i S).trans a.selected) b) ?_)
      (fun _ e => h _ (mem_union_right _ e)))
  intro r hr
  obtain ⟨v,hv,he⟩ := a.direct_use _ hr
  exact a.grade.earn (safe_front (a.fresh (a.outer hr))).clear he
    (a.forced (mem_union_right _ hv)) (by decide)

lemma cost : 2*(S.erase i).card + B.card + M.card + 1 ≤
    (insert g (D.marks (S.erase i) ∪ B ∪ M)).card := by
  have h₀ : g ∉ D.marks (S.erase i) ∪ B ∪ M := notMem_union.mpr
    ⟨notMem_union.mpr ⟨a.lost,fun h => a.outside_inputs (a.outer h) (a.leaves a.leaf)⟩,
      disjoint_left.mp (a.disjoint.mono a.leaves a.sites) a.leaf⟩
  have hf : D.marks (S.erase i) ∪ B ⊆ D.frontline k X Y :=
    union_subset (marked_front ((erase_subset i S).trans a.selected)) (a.outer.trans a.fresh)
  have h₁ : Disjoint (D.marks (S.erase i) ∪ B) M := disjoint_left.mpr fun _ h e =>
    a.below_clear (a.sites e) (hf h)
  rw [card_insert_of_notMem h₀,card_union_of_disjoint h₁,card_union_of_disjoint a.separate.symm]
  have := independent.count a.toRegular.independent ((erase_subset i S).trans a.selected)
  omega

theorem strict : B.card + M.card + 4 ≤ 2*S.card := by
  have := a.cost
  have := card_le_card a.fees
  have := a.cap
  have := card_erase_of_mem a.input
  omega

theorem equality (h : 2*S.card ≤ B.card + M.card + 4) : ¬D.Repeated k X Y B := by
  have := a.cost
  have := a.cap
  have := card_erase_of_mem a.input
  have eq := eq_of_subset_of_card_le a.fees (by omega)
  apply a.distinct_color (b:=!b)
  intro r hr
  obtain ⟨v,hv,he⟩ := a.direct_use _ hr
  obtain ⟨j,_,_,ht⟩ := Frame.front (a.fresh (a.outer hr))
  have hs := safe_front (a.fresh (a.outer hr))
  obtain ⟨c,hc⟩ := a.two hs.clear.mass ht.first he (by simp)
  by_cases he' : c = b
  · subst c
    obtain ⟨u,hu⟩ := a.exit hs.clear
    have hf := hc.swap.force a.grade (a.forced (mem_union_right _ hv))
    have hh := eq.ge (a.grade.earn (hs.step hu).clear hu hf (by decide))
    have h' := mem_sdiff.mp (a.gate_out (a.outer hr) hu)
    have hn := (mem_sdiff.mp h'.1).2
    have h₀ : u ≠ g := fun e => hn (e.symm ▸ a.direct (a.leaves a.leaf))
    have h₁ := (mem_union.mp ((mem_insert.mp hh).resolve_left h₀)).resolve_right
      (fun e => h'.2 (a.sites e))
    exact (hn (union_subset (marked_front ((erase_subset i S).trans a.selected))
      (a.outer.trans a.fresh) h₁)).elim
  exact ⟨j,.gate v,Bool.eq_not_of_ne he' ▸ hc⟩

end Dropped

end QGCT.Quantum.Residual.Frame
