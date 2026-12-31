module

public import QGCT.Catalog.SATMoves

/-!
# Crossing transcripts from arbitrary configurations

This recursive view of CSLib's exact crossing sequence starts at any
configuration. It lets the splicing argument track the whole transcript
as well as the eventual answer, as needed for disjoint rectangles.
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

def side (p : ℕ) (a : Cfg k Bool Q x) := decide (a.inputPos.val ≤ p)

def jump (M : MultiTapeTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) :=
  if side p a = side p (M.step a) then [] else [(M.step a).workOutputSnap]

def trace (M : MultiTapeTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) :
    ℕ → List (WorkOutputSnap k Bool Q)
  | 0 => []
  | t+1 => jump M p a ++ trace M p (M.step a) t

def Ends (M : MultiTapeTM k Bool Q) (a : Cfg k Bool Q x) (t : ℕ) (out : List Bool) :=
  (M.runFrom a t).Halted ∧ (M.runFrom a t).output = out

theorem tail_run (M : MultiTapeTM k Bool Q) (a : Cfg k Bool Q x) (t : ℕ) :
    M.runFrom a (t+1) = M.runFrom (M.step a) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom_succ,ih,← runFrom_succ]

theorem split (M : MultiTapeTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) (t u : ℕ) :
    trace M p a (t+u) = trace M p a t ++ trace M p (M.runFrom a t) u := by
  induction t generalizing a with
  | zero => rw [zero_add]; rfl
  | succ t ih =>
    rw [Nat.succ_add,trace,ih]
    conv_rhs => lhs; rw [trace]
    rw [tail_run,List.append_assoc]

theorem stopped (M : MultiTapeTM k Bool Q) (p : ℕ) (ha : a.Halted) (t : ℕ) :
    trace M p a t = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [trace,jump,step_of_halt ha,↓reduceIte,ih,List.nil_append]

theorem stable (hu : (M.runFrom a u).Halted) (hv : (M.runFrom a v).Halted) (p : ℕ) :
    trace M p a u = trace M p a v := by
  have more {i j : ℕ} (hi : (M.runFrom a i).Halted) (he : i ≤ j) :
      trace M p a j = trace M p a i := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [split,stopped _ _ hi,List.append_nil]
  exact (le_total u v).elim (fun h => (more hu h).symm) (fun h => more hv h)

theorem trace_eq (M : MultiTapeTM k Bool Q) (p : ℕ) (x : List Bool) (t : ℕ) :
    trace M p (M.initCfg x) t = crossingSeq M x t p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [split,ih]
    simp only [crossingSeq,crossingTimes,List.range_succ,List.filter_append,List.map_append]
    congr 1
    simp only [trace,jump,List.append_nil,List.filter_singleton,isCrossingTrans,side,runFrom_succ]
    rw [Bool.cond_eq_ite]
    simp only [bne_iff_ne,ite_not,apply_ite (List.map _),List.map_nil,List.map_singleton]
    congr 1

end Trail

end QGCT.Catalog.Split
