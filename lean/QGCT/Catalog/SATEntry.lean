module

public import QGCT.Catalog.SATFace

/-!
# Resuming a crossing trace on its destination side

A nonempty trace has a first arrival on the opposite side, with
the prescribed work snapshot and with its tail exactly equal to the
remaining crossing trace.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Trail

variable {x y z : List Bool} {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y}
  {c : Cfg k Bool Q z} {u v : ℕ} {e : Bool}

variable {out : List Bool}

theorem Ends.step (H : Ends M a (u+1) out) : Ends M (M.step a) u out := by
  rwa [Ends,tail_run] at H

theorem Ends.back (H : Ends M (M.step a) u out) : Ends M a (u+1) out := by
  rw [Ends,tail_run]
  exact H

theorem Ends.zero (H : Ends M a 0 out) (hc : Align a c) : Ends M c 0 out := by
  obtain ⟨hs,ho,_⟩ := WorkOutputSnap.mk.inj hc.1
  exact ⟨hs.symm.trans H.1,ho.symm.trans H.2⟩

theorem opposite (he : side p a = e) (hm : side p a ≠ side p (M.step a)) :
    side p (M.step a) = !e := by
  rw [he] at hm
  cases e <;> cases h : side p (M.step a) <;> simp_all

theorem enter {snap : WorkOutputSnap k Bool Q} {l : List (WorkOutputSnap k Bool Q)}
    (H : Ends M a u out) (he : side p a = e) (htr : trace M p a u = snap :: l) :
    ∃ (a' : Cfg k Bool Q x) (u' : ℕ), u' < u ∧ Ends M a' u' out ∧
      side p a' = (!e) ∧ a'.inputPos.val = atCut p (!e) ∧
      a'.workOutputSnap = snap ∧ trace M p a' u' = l := by
  induction u generalizing a with
  | zero => simp [trace] at htr
  | succ t ih =>
    by_cases h : side p a = side p (M.step a)
    · rw [trace,jump,ite_eq_left h,List.nil_append] at htr
      obtain ⟨a',t',ht',hh⟩ := ih H.step (h.symm.trans he) htr
      exact ⟨a',t',by omega,hh⟩
    rw [trace,jump,ite_eq_right h,List.singleton_append] at htr
    have ho := opposite he h
    exact ⟨M.step a,t,Nat.lt_succ_self _,H.step,ho,(reach h).trans (congrArg (atCut p) ho),
      List.cons.inj htr⟩

end Trail

end QGCT.Catalog.Split
