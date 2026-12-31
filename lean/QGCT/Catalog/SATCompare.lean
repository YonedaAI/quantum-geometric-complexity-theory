module

public import QGCT.Catalog.SATDense

/-!
# One equality test for each designated word

A comparator with m+1 states can reject one word of length m and
accept every other word. The states record a matching prefix length
until a discrepancy or both word ends. Only this elementary comparison
is implemented. No membership procedure for SAT is involved.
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

namespace Compare

variable (x y : List Bool)

abbrev State (x : List Bool) := Fin (x.length+1)

def answer (b : Bool) : Action 0 Bool (State x) :=
  ⟨0,Fin.elim0,some b,none⟩

def move (q : State x) (a : Option Bool) (_ : Fin 0 → Option Bool) : Action 0 Bool (State x) :=
  if h : q.val < x.length then
    if a = some x[q.val] then ⟨1,Fin.elim0,none,some ⟨q.val+1,by omega⟩⟩
    else answer x true
  else answer x (decide (a ≠ none))

def machine := ofTr (0 : State x) (move x)

def run (i : ℕ) := (machine x).runFrom ((machine x).initCfg y) i

theorem advance {i : ℕ} {q : State x} (hq : (run x y i).state = some q) :
    run x y (i+1) =
      (move x q (run x y i).inputSymbol (run x y i).workTapeSymbols).apply (run x y i) := by
  unfold run at hq ⊢
  rw [runFrom_succ,step_of_state (tm := machine x) hq]
  simp only [machine,tr_ofTr]

def Done (i : ℕ) := x ≠ y ∧ (run x y i).Halted ∧ (run x y i).output = [true]

theorem done_step {i : ℕ} (h : Done x y i) : Done x y (i+1) := by
  have he : run x y (i+1) = run x y i := by
    unfold run
    rw [runFrom_succ]
    exact step_of_halt (tm := machine x) h.2.1
  unfold Done
  rw [he]
  exact h

theorem invariant {i : ℕ} (hi : i ≤ x.length) :
    Done x y i ∨
      (i ≤ y.length ∧ x.take i = y.take i ∧ (run x y i).state = some ⟨i,by omega⟩ ∧
        (run x y i).inputPos.val = i+1 ∧ (run x y i).output = []) := by
  induction i with
  | zero =>
    refine Or.inr ⟨Nat.zero_le _,by simp,rfl,?_,rfl⟩
    exact (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  | succ i ih =>
    rcases ih (by omega) with h|⟨hy,he,hq,hp,ho⟩
    · exact Or.inl (done_step _ _ h)
    have hi' : i < x.length := hi
    by_cases ht : i < y.length
    · have hs := inputSymbolInner (cfg := run x y i) i (by omega) ht
      by_cases hb : y[i] = x[i]
      · refine Or.inr ⟨ht,?_,?_⟩
        · rw [List.take_succ_eq_append_getElem hi,List.take_succ_eq_append_getElem ht,he,hb]
        rw [advance _ _ hq,hs]
        simp only [move,hi',↓reduceDIte,hb,↓reduceIte,Action.apply,ho,Option.toList_none,
          List.append_nil]
        refine ⟨trivial,?_,trivial⟩
        rw [show (1 : SignType) = .pos from rfl,moveInputPos_pos_of_ne_right _ (by omega)]
        simp [hp]
      left
      have hx : x ≠ y := by rintro rfl; exact hb rfl
      refine ⟨hx,?_⟩
      rw [advance _ _ hq,hs]
      simp [move,hi',hb,answer,Cfg.Halted,Action.apply,ho]
    left
    have hs := inputSymbol_eq_none_of_boundary (cfg := run x y i) (Or.inr (by omega))
    have hx : x ≠ y := fun e => ht (e ▸ hi)
    refine ⟨hx,?_⟩
    rw [advance _ _ hq,hs]
    simp [move,hi',answer,Cfg.Halted,Action.apply,ho]

theorem terminal : (run x y (x.length+1)).Halted ∧
    (run x y (x.length+1)).output = [decide (y ≠ x)] := by
  rcases invariant x y (le_refl x.length) with h|⟨hy,he,hq,hp,ho⟩
  · obtain ⟨hn,ht,he⟩ := done_step _ _ h
    simpa [Ne.symm hn] using And.intro ht he
  rcases hy.eq_or_lt with hl|hl
  · have hs := inputSymbol_eq_none_of_boundary (cfg := run x y x.length) (Or.inr (by omega))
    have hu : x = y := by
      simpa [List.take_of_length_le (show y.length ≤ x.length by omega)] using he
    rw [advance _ _ hq,hs]
    subst y
    simp [move,answer,Cfg.Halted,Action.apply,ho]
  have hs := inputSymbolInner (cfg := run x y x.length) x.length (by omega) hl
  have hu : y ≠ x := by rintro rfl; omega
  rw [advance _ _ hq,hs]
  simp [move,answer,Cfg.Halted,Action.apply,ho,hu]

theorem test : (machine x).ComputesInTimeAndSpace y [decide (y ≠ x)] (x.length+1) 0 := by
  obtain ⟨hh,ho⟩ := terminal x y
  unfold run at hh ho
  refine ⟨⟨_,hh,ho⟩,runsInTime_of_halted hh,runsInSpace_of_halted hh ?_⟩
  exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one
    (.ofDeterministic _ _ (x.length+1))).trans_eq (Nat.zero_mul _)

end Compare

end Census

end QGCT.Catalog.Split
