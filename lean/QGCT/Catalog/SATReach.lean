module

public import QGCT.Catalog.SATPairedMenu

/-!
# Every useful sound rejector must inspect the last address bit

Time bounds for a single rejected word already charge nearly the
whole input length. The same configuration comparison as in CSLib's
crossing proof applies to any two equal-length words with a common
initial segment.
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

namespace Census

open Paired

variable {x y : List Bool}

theorem reach (M : MultiTapeTM k Bool Q) (x : List Bool) (t : ℕ) :
    (M.runFrom (M.initCfg x) t).inputPos.val ≤ t+1 := by
  induction t with
  | zero =>
    change (1 : Fin (x.length+2)).val ≤ 1
    simp
  | succ t ih =>
    rw [runFrom_succ]
    cases hq : (M.runFrom (M.initCfg x) t).state with
    | none => rw [step_of_halt hq]; omega
    | some q =>
      rw [step_inputPos_of_state hq,val_moveInputPos_eq_moveInputPosNat]
      exact Nat.sub_le_iff_le_add.mp ((le_add_one_of_moveInputPosNat_eq
        (M.runFrom (M.initCfg x) t).inputPos.isLt rfl).1.trans ih)

theorem locality (M : MultiTapeTM k Bool Q) (hl : x.length = y.length)
    (hp : x.take m = y.take m) (ht : T ≤ m) :
    (M.runFrom (M.initCfg x) T).workOutputSnap = (M.runFrom (M.initCfg y) T).workOutputSnap ∧
      (M.runFrom (M.initCfg x) T).inputPos.val = (M.runFrom (M.initCfg y) T).inputPos.val := by
  induction T with
  | zero =>
    refine ⟨rfl,?_⟩
    change (1 : Fin (x.length+2)).val = (1 : Fin (y.length+2)).val
    simp
  | succ t ih =>
    obtain ⟨hs,hi⟩ := ih (by omega)
    let a := M.runFrom (M.initCfg x) t
    let b := M.runFrom (M.initCfg y) t
    change a.workOutputSnap = b.workOutputSnap at hs
    change a.inputPos.val = b.inputPos.val at hi
    have hu : a.inputPos.val ≤ m := (reach M x t).trans ht
    rw [runFrom_succ,runFrom_succ]
    change (M.step a).workOutputSnap = (M.step b).workOutputSnap ∧
      (M.step a).inputPos.val = (M.step b).inputPos.val
    obtain ⟨hs',ho,hw,hc⟩ := WorkOutputSnap.mk.inj hs
    cases hq : a.state with
    | none =>
      rw [step_of_halt hq,step_of_halt (hs'.symm.trans hq)]
      exact ⟨hs,hi⟩
    | some q =>
      have ha : a.inputSymbol = b.inputSymbol := by
        rw [Cfg.inputSymbol_eq_inputAt,Cfg.inputSymbol_eq_inputAt,← hi]
        unfold inputAt
        split
        · rfl
        rw [← List.getElem?_take_of_lt (j := m) (by omega),hp,
          List.getElem?_take_of_lt (by omega)]
      have hb : a.workTapeSymbols = b.workTapeSymbols :=
        funext fun i => by simp only [Cfg.workTapeSymbols,hc,hw]
      rw [step_of_state hq,step_of_state (hs'.symm.trans hq),ha,hb]
      refine ⟨?_,by simp only [Action.apply_inputPos,val_moveInputPos_eq_moveInputPosNat,hl,hi]⟩
      ext <;> simp [Cfg.workOutputSnap,Action.apply,ho,hw,hc]

theorem flip (i : Name d) (hd : 0 < d) :
    ∃ j : Name d, i ≠ j ∧ (digits i).take (d-1) = (digits j).take (d-1) := by
  let z (v : Bool) := (digits i).take (d-1) ++ [v]
  have hn : ((digits i).take (d-1)).length = d-1 := by simp
  have hl (v : Bool) : (z v).length = d := by unfold z; simp [hn]; omega
  have hu : ∃ v : Bool, digits i ≠ z v := by
    by_contra! h
    have hv := (h true).symm.trans (h false)
    simp [z] at hv
  obtain ⟨v,hv⟩ := hu
  obtain ⟨j,hj⟩ := realizes (z v) (hl v)
  exact ⟨j,fun e => hv (e ▸ hj),by rw [hj]; exact (List.take_left' hn).symm⟩

theorem nearby (p : ℕ) (i : Name d) (hd : 0 < d) :
    ∃ j : Name d, i ≠ j ∧
      (sample p i i).take (span d p-20) = (sample p i j).take (span d p-20) := by
  obtain ⟨j,hij,he⟩ := flip i hd
  refine ⟨j,hij,?_⟩
  rw [pieces,pieces,List.take_append (l₂ := cells (digits i) ++ ending false),
    List.take_append (l₂ := cells (digits j) ++ ending false)]
  apply congrArg
  exact take_cells (Nat.sub_le _ _) (by simp [span]; omega) he _

theorem time {L : Set (List Bool)} (H : Slice M L m T S) (hL : Positive L m)
    (he : span d p = m) (hd : 0 < d) {i : Name d} (hi : sample p i i ∉ L) :
    m-19 ≤ T := by
  by_contra! hn
  obtain ⟨j,hij,hx⟩ := nearby p i hd
  have hw := (sample_length p i i).trans he
  have hz := (sample_length p i j).trans he
  have hu := hL _ hz ((sample_sat p i j).mpr hij)
  have hm := (locality M (hw.trans hz.symm) hx (T := T) (by omega)).1
  have ho := congrArg WorkOutputSnap.output hm
  change (M.runFrom (M.initCfg _) T).output = (M.runFrom (M.initCfg _) T).output at ho
  rw [((H _ hw).runFrom_of_le le_rfl).2,((H _ hz).runFrom_of_le le_rfl).2] at ho
  simp [MultiTapeTM.indicator,hi,hu] at ho

end Census

end QGCT.Catalog.Split
