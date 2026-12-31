module

public import QGCT.Quantum.CrestTerminal

/-!
# Reverse deletion of the last two sites of a mixed chain
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {U L : Finset (Fin C.size)} {r : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

namespace Mixed

variable (a : D.Mixed k P X Y T b U q u v)

include a

theorem impossible : False := by
  have choose (g) (hg : g ∈ D.exits v) :
      ∃ i ∈ D.doubles k X Y, D.Pair g (!b) (.input i) (.gate v) := by
    obtain ⟨i,hi,r,hr⟩ := front (a.bottom hg)
    obtain ⟨c,hp⟩ := a.toRules.two (safe_front (a.bottom hg)).clear.mass hr.first hg (by simp)
    have hn : c ≠ b := fun e => a.clean_terminal hg (e ▸ hp)
    exact ⟨i,double_of_twins hi hr,Bool.eq_not_of_ne hn ▸ hp⟩
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.count];decide)
  let _ : Nonempty (Fin n) := ⟨i⟩
  choose! f hf hp using choose
  let L := (D.exits v).image f
  have ht : L ⊆ D.doubles k X Y := image_subset_iff.mpr hf
  have h : D.Driven k (8*P) X Y L (!b) v := by
    refine ⟨a.broad,ht,?_,?_⟩
    · exact fun _ hg => mem_biUnion.mpr ⟨_,mem_image_of_mem _ hg,(hp _ hg).left⟩
    exact fun _ hg => (hp _ hg).force a.broad.toRules (D.raw _ _ (mem_image_of_mem _ hg))
  refine h.prune (W:={u}) a.wide (a.safe _ (by simp)) (a.middle (by simp))
    (fun _ he => mem_singleton.mp he ▸ ⟨a.safe _ (by simp),a.single⟩)
    (disjoint_singleton_right.mpr ?_) card_image_le (a.upper.trans (by decide)) ?_
  · exact fun he => (mem_sdiff.mp (a.middle (show u ∈ ({q,u,v} : Finset _) by simp))).2
      (marked_front ht he)
  rw [card_singleton]
  exact a.upper

end Mixed

end QGCT.Quantum.Residual.Frame
