module

public import QGCT.Catalog.SATTrail

/-!
# Locality within one side of the input boundary

At a crossing the new position is determined by the destination
side. Inside one side, agreement of the symbols on that side,
the input position and the work snapshot propagates by one step.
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

def Face (p : ℕ) (e : Bool) (x z : List Bool) :=
  x.length = z.length ∧ ∀ j, decide (j ≤ p) = e → inputAt x j = inputAt z j

theorem from_left (hl : x.length = z.length) (ht : x.take p = z.take p) :
    Face p true x z := by
  refine ⟨hl,fun j hj => ?_⟩
  have hh := of_decide_eq_true hj
  unfold inputAt
  split
  · rfl
  rw [← List.getElem?_take_of_lt (j := p) (by omega),ht,List.getElem?_take_of_lt (by omega)]

theorem from_right (hl : y.length = z.length) (ht : y.drop p = z.drop p) :
    Face p false y z := by
  refine ⟨hl,fun j hj => ?_⟩
  have hh := of_decide_eq_false hj
  have hx := congrArg (fun l => l[j-1-p]?) ht
  simp only [List.getElem?_drop,show p + (j-1-p) = j-1 by omega] at hx
  unfold inputAt
  split
  · rfl
  exact hx

def Align (a : Cfg k Bool Q x) (c : Cfg k Bool Q z) :=
  a.workOutputSnap = c.workOutputSnap ∧ a.inputPos.val = c.inputPos.val

theorem Align.side_eq (H : Align a c) (p : ℕ) : side p a = side p c := by rw [side,side,H.2]

theorem Align.jump_eq (H : Align a c) (M : MultiTapeTM k Bool Q) (p : ℕ)
    (H' : Align (M.step a) (M.step c)) : jump M p a = jump M p c := by
  rw [jump,jump,H.side_eq,H'.side_eq,H'.1]

theorem Align.advance (H : Align a c) (M : MultiTapeTM k Bool Q) (h : Face p e x z)
    (he : side p a = e) : Align (M.step a) (M.step c) := by
  obtain ⟨hs,ho,hw,hc⟩ := WorkOutputSnap.mk.inj H.1
  cases hq : a.state with
  | none =>
    rw [step_of_halt hq,step_of_halt (hs.symm.trans hq)]
    exact H
  | some q =>
    have ha : a.inputSymbol = c.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt,Cfg.inputSymbol_eq_inputAt,← H.2]
      exact h.2 _ he
    have hb : a.workTapeSymbols = c.workTapeSymbols :=
      funext fun i => by simp only [Cfg.workTapeSymbols,hc,hw]
    rw [step_of_state hq,step_of_state (hs.symm.trans hq),ha,hb]
    refine ⟨?_,by simp only [Action.apply_inputPos,val_moveInputPos_eq_moveInputPosNat,h.1,H.2]⟩
    ext <;> simp [Cfg.workOutputSnap,Action.apply,ho,hw,hc]

def atCut (p : ℕ) (e : Bool) := if e then p else p+1

theorem reach (hs : side p a ≠ side p (M.step a)) :
    (M.step a).inputPos.val = atCut p (side p (M.step a)) := by
  have hm : (M.step a).inputPos.val-1 ≤ a.inputPos.val ∧
      a.inputPos.val ≤ (M.step a).inputPos.val+1 := by
    cases hq : a.state with
    | none => rw [step_of_halt hq]; omega
    | some q =>
      rw [step_inputPos_of_state hq,val_moveInputPos_eq_moveInputPosNat]
      exact le_add_one_of_moveInputPosNat_eq a.inputPos.isLt rfl
  unfold side at *
  unfold atCut
  by_cases h₁ : a.inputPos.val ≤ p <;> by_cases h₂ : (M.step a).inputPos.val ≤ p <;>
    simp only [h₁,h₂,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] at hs ⊢ <;>
    first | contradiction | omega

end Trail

end QGCT.Catalog.Split
