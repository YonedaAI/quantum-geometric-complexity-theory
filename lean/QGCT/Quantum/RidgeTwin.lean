module

public import QGCT.Quantum.RidgeFollowers

/-!
# A repeated boundary label and the four-label case
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Halo

variable (a : D.Halo k P X Y T U V F)

include a

lemma twin_fresh (hi : i ∈ D.doubles k X Y) (hg : g ∈ F) (hh : h ∈ F)
    (he : D.Twins i g h) : i ∉ T := by
  intro h
  obtain ⟨q,hq,hr⟩ := a.represented h
  rw [a.twins (mem_sdiff.mp hi).1 he] at hr
  rcases mem_insert.mp hr with rfl|e
  · exact a.outside_inputs hg hq
  exact a.outside_inputs hh ((mem_singleton.mp e) ▸ hq)

lemma twin_far (hi : i ∈ D.doubles k X Y) (hg : g ∈ F) (hh : h ∈ F)
    (he : D.Twins i g h) : g ∉ D.marks T := by
  intro hm
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hm
  have eq := independent.single a.toRegular.independent (a.targets hj) hi hr he.first
  exact a.twin_fresh hi hg hh he (eq ▸ hj)

lemma twin_pick (hi : i ∈ D.doubles k X Y) (hg : g ∈ F) (hh : h ∈ F)
    (he : D.Twins i g h) (b : Bool) :
    ∃ g ∈ F, ∃ h ∈ F, D.Twins i g h ∧ ∃ p, D.Pair g b (.input i) p := by
  obtain ⟨c,w,hc⟩ := a.pair (mem_sdiff.mp hi).1 he
  by_cases e : c = b
  · exact ⟨_,hg,_,hh,he,w,e ▸ hc⟩
  obtain ⟨p,hp⟩ := a.other (mem_sdiff.mp hi).1 he hc
  have h' : (!c) = b := by cases c <;> cases b <;> simp_all
  exact ⟨_,hh,_,hg,he.swap,p,h' ▸ hp⟩

end Halo

namespace Painted

variable (a : D.Painted k P X Y S T b U V F)

include a

lemma pair_cap (hi : i ∈ D.doubles k X Y) (hg : g ∈ F) (hh : h ∈ F)
    (he : D.Twins i g h) :
    F.card ≤ 5 ∧ (S.card ≤ 4 → F.card = 2) := by
  obtain ⟨g,hg,h,hh,he,p,hp⟩ := a.twin_pick hi hg hh he b
  let R := F ∩ D.marks S
  have hn (g h) (hg : g ∈ F) (hh : h ∈ F) (he : D.Twins i g h) : g ∉ R := by
    intro hr
    obtain ⟨j,hj,hg'⟩ := mem_biUnion.mp (mem_inter.mp hr).2
    exact a.twin_far hi hg hh he (mem_biUnion.mpr ⟨j,a.chosen hj,hg'⟩)
  have hl : insert h (insert g R) ⊆ F := insert_subset hh (insert_subset hg inter_subset_left)
  have h₁ := card_le_card hl
  rw [card_insert_of_notMem (show h ∉ insert g R by simp [he.ne.symm,hn _ _ hh hg he.swap]),
    card_insert_of_notMem (hn _ _ hg hh he)] at h₁
  have h₂ := a.occupied (H:=insert g R) (insert_subset hg inter_subset_left) (by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact a.sink_fixed hg (Or.inr ⟨_,_,hp⟩)
    exact a.sink_fixed (mem_inter.mp hr).1 (Or.inl (mem_inter.mp hr).2))
  rw [card_insert_of_notMem (hn _ _ hg hh he)] at h₂
  have := a.pressure
  have := a.min
  have := (card_le_card a.chosen).trans_eq a.size
  unfold R at h₁ h₂
  omega

theorem terminal_pair (hs : S.card ≤ 4) : D.TerminalPair k X Y U V := by
  have hf := a.slim hs
  have h₁ : (F ∩ D.marks T).card ≤ F.card := card_le_card inter_subset_left
  obtain ⟨i,hi,g,hg,h,hh,he⟩ := a.collision (by omega) (by omega)
  exact a.paired ((a.pair_cap hi hg hh he).2 hs)

end Painted

end QGCT.Quantum.Residual.Frame
