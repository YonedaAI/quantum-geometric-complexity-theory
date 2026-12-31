module

public import QGCT.Quantum.EscapeInputs

/-!
# Adjusting the two evaluations at a boundary gate

At the later use, keep the earlier gate at its prescribed common value. No earlier wire changes, even when that gate was an ancestor of the current one.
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


lemma eval (hg : g ∈ B) (x : BitString n) :
    sig C g x = logic (bit C g) (x (D.label g)) (D.inbound g x) :=
  (D.pair _ hg).eval x

/-- The earlier reader has a parent strictly before both readers. -/
lemma free_parent (hg : g ∈ B) (hh : h ∈ B) (lt : g < h) (e : D.label g = D.label h)
    (x : BitString n) (u : Bool) (r) (hr : r < g) :
    sig C r (Function.update x (D.label g) u) = sig C r x := by
  refine agree x _ u g.val ?_ r hr
  intro t ht he
  rcases D.limit _ hg _ hh lt.ne e _ he with rfl|rfl <;> omega

/-- For a later use the earlier reader can be kept fixed even when
its gate has a path to the parent of this reader. -/
lemma locked_parent (hg : g ∈ B) (hh : h ∈ B) (lt : h < g) (e : D.label g = D.label h)
    (x : BitString n) (u : Bool)
    (hu : logic (bit C h) u (D.inbound h x) = sig C h x)
    (r) (hr : r < g) :
    sig C r (Function.update x (D.label g) u) = sig C r x := by
  refine agree x _ u g.val ?_ r hr
  intro t ht he
  rcases D.limit _ hg _ hh lt.ne' e _ he with ht'|ht'
  · omega
  subst t
  rw [D.eval hh (Function.update _ _ _),e,Function.update_self,
    D.preserve hh (Function.update_of_ne (D.not_target hh).symm u x)
      (D.free_parent hh hg lt e.symm x u),hu]

def stage (z : BitString n) (k : ℕ) :=
  ∃ x y, D.Inputs z x y ∧ D.upto x y k

lemma advance (hz : D.Inputs z x y) (hu : D.upto x y g.val) (ha : D.good x y g) :
    D.stage z (g.val+1) := by
  refine ⟨x,y,hz,fun r hr => ?_⟩
  rcases (Nat.lt_succ_iff.mp hr).eq_or_lt with he|he
  · exact (Fin.ext he : r = g).symm ▸ ha
  exact hu r he

lemma start_shared (hz : D.Inputs z x y) (hu : D.upto x y g.val)
    (hg : g ∈ B) (hh : h ∈ B) (lt : g < h) (e : D.label g = D.label h) :
    D.stage z (g.val+1) := by
  obtain ⟨a,d,ha,hd⟩ := first (bit C g) (bit C h) (D.barrier_mono hu hg (by rw [hz.low,hz.high];decide))
  have hx := D.free_parent hg hh lt e x a
  have hy := D.free_parent hg hh lt e y d
  have hs : D.shared (D.label g) := ⟨g,hg,h,hh,lt.ne,rfl,e.symm⟩
  have ux := D.preserve hg (Function.update_of_ne (D.not_target hg).symm a x) hx
  have uy := D.preserve hg (Function.update_of_ne (D.not_target hg).symm d y) hy
  apply D.advance (D.change hz hg hs a d) (D.keep hu
    (Function.update_of_ne (D.not_target hg).symm a x)
    (Function.update_of_ne (D.not_target hg).symm d y) hx hy)
  refine ⟨fun hp => (D.outside _ hg hp).elim,?_,?_⟩
  · intro _
    rw [D.eval hg,D.eval hg,Function.update_self,Function.update_self,ux,uy,ha,hd]
  intro _ r hr l e'
  obtain rfl := D.mate_unique hg hh lt.ne e hr l.ne e'
  rw [D.eval hg,Function.update_self,ux,uy,ha]

lemma finish_shared (hz : D.Inputs z x y) (hu : D.upto x y g.val)
    (hg : g ∈ B) (hh : h ∈ B) (lt : h < g) (e : D.label g = D.label h) :
    D.stage z (g.val+1) := by
  have hu' : D.upto x y h.val := fun _ l => hu _ (Nat.lt_trans l lt)
  obtain ⟨a,d,ha,hd,he⟩ := both (bit C h) (bit C g)
    (D.barrier_mono hu' hh (by rw [hz.low,hz.high];decide)) (D.barrier_mono hu hg (by rw [hz.low,hz.high];decide))
  have eh := (hu h lt).2.2 hh g hg lt e.symm
  have hx := D.locked_parent hg hh lt e x a (ha.trans eh.symm)
  have hy := D.locked_parent hg hh lt e y d
    (hd.trans (eh.symm.trans ((hu h lt).2.1 (D.outside _ hh))))
  have hs : D.shared (D.label g) := ⟨g,hg,h,hh,lt.ne',rfl,e.symm⟩
  apply D.advance (D.change hz hg hs a d) (D.keep hu
    (Function.update_of_ne (D.not_target hg).symm a x)
    (Function.update_of_ne (D.not_target hg).symm d y) hx hy)
  refine ⟨fun hp => (D.outside _ hg hp).elim,?_,?_⟩
  · intro _
    rw [D.eval hg,D.eval hg,Function.update_self,Function.update_self,
      D.preserve hg (Function.update_of_ne (D.not_target hg).symm a x) hx,
      D.preserve hg (Function.update_of_ne (D.not_target hg).symm d y) hy,he]
  intro _ r hr l e'
  have := D.mate_unique hg hh lt.ne' e hr l.ne e'
  omega

end Barrier

end QGCT.Quantum.Escape
