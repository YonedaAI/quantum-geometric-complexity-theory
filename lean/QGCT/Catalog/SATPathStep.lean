module

public import QGCT.Catalog.SATCoinMoves
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.NondeterministicTISP

/-!
# Local choices for nondeterministic accepting paths

A finite trajectory can be recorded as a sequence of deterministic
actions, checked against the transition relation at the point of
use. This representation also handles stuck states. No totality
assumption is made on the nondeterministic machine.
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

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

def Enabled (N : MultiTapeNTM k Bool Q) (M : MultiTapeTM k Bool Q) (a : Cfg k Bool Q x) :=
  ∀ q, a.state = some q → N.Tr q a.inputSymbol a.workTapeSymbols
    (M.tr q a.inputSymbol a.workTapeSymbols)

theorem Enabled.step (h : Enabled N M a) : N.Step a (M.step a) := by
  cases hq : a.state with
  | none => exact (MultiTapeNTM.step_of_halt hq).mpr (step_of_halt hq)
  | some q =>
    unfold MultiTapeNTM.Step
    rw [hq]
    exact ⟨_,h q hq,step_of_state hq⟩

theorem Enabled.transfer (h : Enabled N M a) (he : Align a c)
    (hf : Face p e x z) (ha : Trail.side p a = e) : Enabled N M c := by
  obtain ⟨hs,_,hw,hc⟩ := WorkOutputSnap.mk.inj he.1
  have h₁ : a.inputSymbol = c.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt,Cfg.inputSymbol_eq_inputAt,← he.2]
    exact hf.2 _ ha
  have h₂ : a.workTapeSymbols = c.workTapeSymbols :=
    funext fun i => by simp only [Cfg.workTapeSymbols,hc,hw]
  unfold Enabled at *
  rwa [hs,h₁,h₂] at h

theorem choose_move (h : N.Step a a') :
    ∃ M : MultiTapeTM k Bool Q, Enabled N M a ∧ M.step a = a' := by
  cases hq : a.state with
  | none =>
    let action : Action k Bool Q := ⟨0,fun _ => (none,0),none,none⟩
    refine ⟨ofTr N.q₀ (fun _ _ _ => action),fun q hh => ?_,?_⟩
    · rw [hq] at hh
      contradiction
    exact (step_of_halt hq).trans ((MultiTapeNTM.step_of_halt hq).mp h).symm
  | some q =>
    unfold MultiTapeNTM.Step at h
    rw [hq] at h
    obtain ⟨action,ht,rfl⟩ := h
    refine ⟨ofTr N.q₀ (fun _ _ _ => action),?_,?_⟩
    · intro q' hq'
      obtain rfl := Option.some.inj (hq.symm.trans hq')
      rw [tr_ofTr]
      exact ht
    rw [step_of_state hq,tr_ofTr]

def Branch (N : MultiTapeNTM k Bool Q) (a : Cfg k Bool Q x) :
    List (MultiTapeTM k Bool Q) → Prop
  | [] => a.Halted ∧ a.output = [true]
  | M :: l => Enabled N M a ∧ Branch N (M.step a) l

def scan (p : ℕ) (a : Cfg k Bool Q x) :
    List (MultiTapeTM k Bool Q) → List (WorkOutputSnap k Bool Q)
  | [] => []
  | M :: l => jump M p a ++ scan p (M.step a) l

def Finish (N : MultiTapeNTM k Bool Q) (a : Cfg k Bool Q x) :=
  ∃ π : N.RunPath x, π.head = a ∧ π.last.Halted ∧ π.last.output = [true]

theorem Finish.stopped (N : MultiTapeNTM k Bool Q) (ha : a.Halted)
    (ho : a.output = [true]) : Finish N a :=
  ⟨RelSeries.singleton _ a,rfl,ha,ho⟩

theorem Finish.prev (hs : N.Step a a') (h : Finish N a') : Finish N a := by
  obtain ⟨π,rfl,hh,ho⟩ := h
  exact ⟨π.cons a hs,rfl,by rw [RelSeries.last_cons]; exact hh,
    by rw [RelSeries.last_cons]; exact ho⟩

theorem Finish.accepts (h : Finish N (N.initCfg x)) : N.Accepts x := by
  obtain ⟨π,hh,ht,ho⟩ := h
  exact ⟨⟨π,hh⟩,ht,ho⟩


end Paths

end QGCT.Catalog.Split
