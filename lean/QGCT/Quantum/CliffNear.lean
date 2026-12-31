module

public import QGCT.Quantum.CliffDistant

/-!
# Only one crossing is possible at equality
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {g h q u v : Fin C.size} {p : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)}
    {B : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Shade

variable (a : D.Shade k P X Y T U V F S b L M B)

include a

lemma upper (he : S.Nonempty) : B.card + M.card < 2*S.card := by
  have := a.account he
  have hL : distant D P Y S b U V M B ⊆ Quad.extra D P Y S b M B := filter_subset _ _
  have := card_le_card hL
  have := a.overlap
  by_cases hz : (B ∩ D.marks S).card = 0
  · omega
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  have := a.two_paid hg
  omega

lemma cross (hg : g ∈ L ∪ M) (he : q ∈ D.exits g) (hn : q ∉ B ∪ (L ∪ M)) :
    q ∈ Quad.extra D P Y S b M B \ distant D P Y S b U V M B := by
  obtain ⟨hb,hn⟩ := notMem_union.mp hn
  have hu := (mem_union.mp (a.after _ hg he)).resolve_left hb
  have hc := a.internal_clear hu
  have hm : q ∉ D.marks S := by
    intro h
    have hd := (mem_union.mp hu).resolve_right fun e => a.below_clear e (marked_front a.selected h)
    exact hn (mem_union_left _ (a.marked hd h))
  have hsub : L ∪ M ⊆ U ∪ V := union_subset_union a.leaves a.sites
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a.grade.earn hc he (a.priced _ hg) (by decide),
    notMem_union.mpr ⟨notMem_union.mpr ⟨hm,hb⟩,(notMem_union.mp hn).2⟩⟩,
    fun h => (mem_filter.mp h).2 _ (hsub hg) he⟩

lemma limit (he : S.Nonempty) (h : 2*S.card ≤ B.card+M.card+2) :
    (Quad.extra D P Y S b M B \ distant D P Y S b U V M B).card ≤ 1 := by
  have := a.account he
  have := a.overlap
  have hL : distant D P Y S b U V M B ⊆ Quad.extra D P Y S b M B := filter_subset _ _
  rw [card_sdiff_of_subset hL]
  by_cases hz : (B ∩ D.marks S).card = 0
  · omega
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  have := a.two_paid hg
  omega

lemma tight (he : S.Nonempty) (h : 2*S.card ≤ B.card+M.card+2)
    (hc : (Quad.extra D P Y S b M B \ distant D P Y S b U V M B).Nonempty) :
    (distant D P Y S b U V M B).card = 0 ∧ (B ∩ D.marks S).card = 0 := by
  have := a.account he
  have := a.overlap
  have h₁ := card_pos.mpr hc
  have hL : distant D P Y S b U V M B ⊆ Quad.extra D P Y S b M B := filter_subset _ _
  rw [card_sdiff_of_subset hL] at h₁
  by_cases hz : (B ∩ D.marks S).card = 0
  · omega
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  have := a.two_paid hg
  omega

lemma opposite (h : (distant D P Y S b U V M B).card = 0) (hg : g ∈ B) :
    ∃ i p, D.Pair g (!b) (.input i) p := by
  obtain ⟨v,hv,he⟩ := a.direct_use _ hg
  obtain ⟨i,hi,_,ht⟩ := Frame.front (a.fresh (a.outer hg))
  have hs := safe_front (a.fresh (a.outer hg))
  obtain ⟨c,hc⟩ := a.two hs.clear.mass ht.first he (by simp)
  by_cases he' : c = b
  · subst c
    obtain ⟨u,hu⟩ := a.exit hs.clear
    have hf := hc.swap.force a.grade (a.priced _ (mem_union_right _ hv))
    exact ((card_pos.mpr ⟨_,a.successor_paid hg hu hf⟩).ne' h).elim
  exact ⟨i,.gate v,Bool.eq_not_of_ne he' ▸ hc⟩

end Shade

end QGCT.Quantum.Residual.Frame
