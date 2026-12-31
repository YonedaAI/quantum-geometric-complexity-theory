module

public import QGCT.Quantum.OutletAdjust

/-!
# Monotone boundaries in residual frames cannot distinguish one coordinate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

open QGCT.Quantum.Surplus (logic logic_force)
open QGCT.Quantum.Escape (required first both ordered)

variable {n k t K : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
  {π : BitString n → Prop} {R : Frame C A π} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Prepared

variable (D : R.Prepared i P B)

lemma ordinary (hz : D.Inputs z x y) (hu : D.upto x y g.val) (hb : g ∉ B) :
    D.good x y g := by
  refine ⟨?_,?_,fun h => (hb h).elim⟩
  · intro hp
    rcases D.mono _ hp with ⟨b,u,v,e,hflip⟩|⟨hf,_,hn⟩
    swap
    · rw [D.negate hp hn,D.negate hp hn,hz.low,hz.high,hf]
      decide
    have ha (w) (hw : g ∈ R.readers w) :
        traceAt C (D.ready x) w ≤ traceAt C (D.ready y) w := by
      cases w with
      | input j =>
        change D.ready x j ≤ D.ready y j
        by_cases ne : j = i
        · subst j
          have hi : i ∈ D.labels := mem_insert_self _ _
          rw [D.value _ hi,D.value _ hi,hz.low,hz.high,hflip hw]
          decide
        exact (D.same x y (hz.same j ne (fun hs => hb (D.shared_gate hs hw).1))).le
      | gate r =>
        have ht := (R.prior _ _ (feeds hw)).1
        have hr := hu _ (exit_lt hw)
        change sig C r (D.ready x) ≤ sig C r (D.ready y)
        rw [← D.live ht,← D.live ht]
        by_cases he : r ∈ P
        · exact hr.1 he
        exact (hr.2.1 he).le
    have hg : g ∈ P ∪ B := mem_union_left _ hp
    rw [D.explain hg _ _ _ _ e,D.explain hg _ _ _ _ e]
    exact ordered _ (ha _ e.left) (ha _ e.right)
  intro hp
  apply D.unchanged
  · intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self _ _)
    exact hz.same _ ne (fun h => hj (D.shared_mem h))
  · exact fun r hr he => by_contra fun hn => he ((hu _ hr).2.1 hn)
  · intro j hj
    have ne : j ≠ i := fun e => hp (D.raw (e ▸ hj))
    exact hz.same j ne (fun hs => hb (D.shared_gate hs hj).1)
  exact fun _ h => (hu _ (exit_lt h)).2.1 fun er =>
    (mem_union.mp (D.exit _ er h)).elim hp hb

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
    ∃ x y, x i = D.reverse ∧ y i = !D.reverse ∧
      (∀ j ∉ D.labels, x j = z j ∧ y j = z j) ∧
      ∀ g ∉ P, D.gate g x = D.gate g y := by
  obtain ⟨x,y,hz,hu⟩ := D.build z C.size le_rfl
  refine ⟨x,y,hz.low,hz.high,?_,fun g hg => (hu _ g.isLt).2.1 hg⟩
  intro j hj
  have ne : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self _ _)
  exact ⟨hz.outside _ hj,(hz.same j ne (fun e => hj (D.shared_mem e))).symm.trans
    (hz.outside _ hj)⟩

end Prepared

end Frame
end QGCT.Quantum.Residual
