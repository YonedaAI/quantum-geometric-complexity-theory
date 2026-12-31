module

public import QGCT.Catalog.SATRowsAll

/-!
# A one-sided prefix comparison at the required reading time

On words of a fixed length, a comparator may ignore everything after
the designated prefix. It needs one state per matched prefix length
and no work tapes.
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

namespace Rows

open Paired

namespace Inspect

open Census.Compare (State answer)

variable (x y : List Bool)

def move (q : State x) (a : Option Bool) (_ : Fin 0 → Option Bool) : Action 0 Bool (State x) :=
  if h : q.val < x.length then
    if a = some x[q.val] then ⟨1,Fin.elim0,none,some ⟨q.val+1,by omega⟩⟩
    else answer x true
  else answer x false

def machine := ofTr (0 : State x) (move x)

def run (i : ℕ) := (machine x).runFrom ((machine x).initCfg y) i

theorem advance {i : ℕ} {q : State x} (hq : (run x y i).state = some q) :
    run x y (i+1) =
      (move x q (run x y i).inputSymbol (run x y i).workTapeSymbols).apply (run x y i) := by
  unfold run at hq ⊢
  rw [runFrom_succ,step_of_state (tm := machine x) hq]
  simp only [machine,tr_ofTr]

theorem stopped {i : ℕ} (h : (run x y i).Halted) : run x y (i+1) = run x y i := by
  unfold run
  rw [runFrom_succ]
  exact step_of_halt (tm := machine x) h

theorem at_cut (hy : x.length ≤ y.length) {i : ℕ} (hi : i ≤ x.length) :
    if x.take i = y.take i then
      (run x y i).state = some ⟨i,by omega⟩ ∧
      (run x y i).inputPos.val = i+1 ∧ (run x y i).output = []
    else (run x y i).Halted ∧ (run x y i).output = [true] := by
  induction i with
  | zero =>
    rw [ite_eq_left (by simp : x.take 0 = y.take 0)]
    refine ⟨rfl,?_,rfl⟩
    exact (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  | succ i ih =>
    have hx : i < x.length := hi
    have ht := hx.trans_le hy
    have hh : x.take (i+1) = y.take (i+1) ↔ x.take i = y.take i ∧ x[i] = y[i] := by
      rw [List.take_succ_eq_append_getElem hx,List.take_succ_eq_append_getElem ht,
        List.append_singleton_inj]
    specialize ih hx.le
    split at ih
    · rename_i he
      obtain ⟨hq,hp,ho⟩ := ih
      have hs := inputSymbolInner (cfg := run x y i) i (by omega) ht
      by_cases hb : y[i] = x[i]
      · rw [ite_eq_left (hh.mpr ⟨he,hb.symm⟩),advance _ _ hq,hs]
        simp only [move,hx,↓reduceDIte,hb,↓reduceIte,Action.apply,ho,Option.toList_none,
          List.append_nil]
        refine ⟨trivial,?_,trivial⟩
        rw [show (1 : SignType) = .pos from rfl,moveInputPos_pos_of_ne_right _ (by omega)]
        simp [hp]
      rw [ite_eq_right (mt hh.mp (fun h => hb h.2.symm)),advance _ _ hq,hs]
      simp [move,hx,hb,answer,Cfg.Halted,Action.apply,ho]
    rename_i he
    rw [ite_eq_right (mt hh.mp (fun h => he h.1)),stopped _ _ ih.1]
    exact ih

def outside (x : List Bool) : Set (List Bool) := {y | x ≠ y.take x.length}

theorem decision (hy : x.length ≤ y.length) : (run x y (x.length+1)).Halted ∧
    (run x y (x.length+1)).output = [MultiTapeTM.indicator (outside x) y] := by
  have hh := at_cut x y hy le_rfl
  rw [List.take_length] at hh
  split at hh
  · rename_i he
    obtain ⟨hq,_,ho⟩ := hh
    rw [advance _ _ hq]
    have hn : y ∉ outside x := fun h => h he
    simp [move,answer,Cfg.Halted,Action.apply,ho,MultiTapeTM.indicator,hn]
  rename_i he
  have hn : y ∈ outside x := he
  rw [stopped _ _ hh.1]
  simpa [MultiTapeTM.indicator,hn] using hh

theorem cheap (hm : x.length ≤ m) : Cheap (outside x) m (Census.upper x.length) := by
  refine ⟨0,State x,inferInstance,machine x,x.length+1,0,?_,?_⟩
  · intro y hy
    obtain ⟨hh,ho⟩ := decision x y (hm.trans_eq hy.symm)
    unfold run at hh ho
    refine ⟨⟨_,hh,ho⟩,runsInTime_of_halted hh,runsInSpace_of_halted hh ?_⟩
    exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one
      (.ofDeterministic _ _ (x.length+1))).trans_eq (Nat.zero_mul _)
  simp [costBits,snapshotBitBudget,State,Nat.card_eq_fintype_card,Census.upper]

end Inspect

end Rows

end QGCT.Catalog.Split
