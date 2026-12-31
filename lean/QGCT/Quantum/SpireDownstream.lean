module

public import QGCT.Quantum.SpireThree

/-!
# Forcing downstream controls removes a private upstream region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h u : Fin C.size} {b : Bool} {Y H : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {W : Finset (Fin C.size)}

open scoped Classical

namespace Driven

variable (a : D.Driven k P X Y T b u)

include a

theorem prune (ha : D.exhausted P X Y) (hs : D.Clear Y u)
    (hr : u ∈ D.rest k X Y)
    (hh : ∀ g ∈ W, D.Clear Y g ∧ D.exits g = {u})
    (hn : Disjoint (D.marks T) W) (ht : T.card ≤ (D.exits u).card)
    (hc : (D.exits u).card ≤ 3) (hw : (D.exits u).card ≤ W.card + 1) : False := by
  let H := D.downstream P Y T b u
  have lt (g) (hg : g ∈ W) : g < u := exit_lt (show u ∈ D.exits g by rw [(hh _ hg).2];simp)
  have h₁ : u ∉ D.marks T := fun h => (mem_sdiff.mp hr).2 (marked_front a.targets h)
  have h₂ : u ∉ H := fun h => (mem_filter.mp h).2.1.false
  have h₃ : Disjoint (insert u (D.marks T ∪ H)) W := by
    apply disjoint_right.mpr
    intro g hg h
    rcases mem_insert.mp h with e|h
    · exact (lt g hg).ne e
    exact (mem_filter.mp ((mem_union.mp h).resolve_left (disjoint_right.mp hn hg))).2.1.not_ge
      (lt g hg).le
  refine ha.prune (T:=T) (H:=D.marks T ∪ H) (W:=W) (b:=b)
    (fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.targets h)).1) (ht.trans hc)
    (union_subset (a.marked_paid a.targets b) (filter_subset _ _)) hs (notMem_union.mpr ⟨h₁,h₂⟩)
    hh h₃ (a.enters.trans subset_union_left) a.forcing ?_
  have h : Disjoint (D.marks T) H :=
    disjoint_right.mpr fun _ h => (mem_filter.mp h).2.2
  rw [card_union_of_disjoint h]
  have := independent.count a.toRegular.independent a.targets
  have : (D.exits u).card ≤ H.card := a.count hc
  omega

end Driven

end QGCT.Quantum.Residual.Frame
