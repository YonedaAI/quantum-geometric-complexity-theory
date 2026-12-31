module

public import QGCT.Quantum.EscapeAdjust

/-!
# Collision behind a boundary of one- and two-use control gates

This finite collision theorem is independent of Hamiltonian cycle. It holds even if controls or exterior gates have other paths through the circuit, subject to the two-reader hypothesis for a shared boundary control.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

variable {n k : ℕ} {C : Circuit signature n 1} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Barrier

variable (D : Barrier C i P B)


lemma ordinary (hz : D.Inputs z x y) (hu : D.upto x y g.val) (hb : g ∉ B) :
    D.good x y g := by
  refine ⟨?_,?_,fun h => (hb h).elim⟩
  · intro hp
    apply mono_gate (D.mono _ hp)
    intro w hw
    cases w with
    | input j =>
      change x j ≤ y j
      by_cases ne : j = i
      · rw [ne,hz.low,hz.high]
        decide
      exact (hz.same j ne (fun hs => hb (D.shared_gate hs hw).1)).le
    | gate r =>
      have hr := hu _ (before hw)
      by_cases he : r ∈ P
      · exact hr.1 he
      exact (hr.2.1 he).le
  intro hp
  apply congr_gate
  intro w hw
  cases w with
  | input j =>
    have ne : j ≠ i := fun e => (D.raw _ (e ▸ hw)).elim hp hb
    exact hz.same j ne (fun hs => hb (D.shared_gate hs hw).1)
  | gate r =>
    exact (hu _ (before hw)).2.1 fun er => hb (D.exit _ er _ hw hp)

lemma next (hz : D.Inputs z x y) (hu : D.upto x y g.val) : D.stage z (g.val+1) := by
  by_cases hg : g ∈ B
  swap
  · exact D.advance hz hu (D.ordinary hz hu hg)
  by_cases hs : D.shared (D.label g)
  · obtain ⟨h,hh,ne,e⟩ := D.mate hg hs
    rcases ne.lt_or_gt with l|l
    · exact D.start_shared hz hu hg hh l e
    exact D.finish_shared hz hu hg hh l e
  apply D.advance hz hu
  refine ⟨fun hp => (D.outside _ hg hp).elim,?_,?_⟩
  · intro _
    rw [D.eval hg,D.eval hg,← hz.same _ (D.not_target hg) hs,
      hz.fixed _ hg hs,logic_force,logic_force]
  intro _ r hr lt e
  exact (hs ⟨g,hg,r,hr,lt.ne,rfl,e.symm⟩).elim

lemma build (z : BitString n) (k : ℕ) (hk : k ≤ C.size) : D.stage z k := by
  induction k with
  | zero => exact ⟨_,_,D.start_inputs z,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨x,y,hz,hu⟩ := ih (by omega)
    exact D.next (g := ⟨k,hk⟩) hz hu

/-- For every prescribed exterior there are fillings differing at i
that agree on every gate outside the region. The other coordinates
that may differ are just the controls of its immediate exits. -/
theorem collision (z : BitString n) :
    ∃ x y, x i = false ∧ y i = true ∧
      (∀ j ∉ D.labels, x j = z j ∧ y j = z j) ∧
      ∀ g ∉ P, sig C g x = sig C g y := by
  obtain ⟨x,y,hz,hu⟩ := D.build z C.size le_rfl
  refine ⟨x,y,hz.low,hz.high,?_,fun g hg => (hu _ g.isLt).2.1 hg⟩
  intro j hj
  have ne : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self _ _)
  exact ⟨hz.outside _ hj,(hz.same j ne (fun e => hj (D.shared_mem e))).symm.trans
    (hz.outside _ hj)⟩

end Barrier

end QGCT.Quantum.Escape
