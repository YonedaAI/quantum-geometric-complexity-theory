module

public import QGCT.Catalog.SATScreen
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Finite slice upper bound by a prefix tree

States are binary prefixes of length at most r. The terminal edges
store the supplied finite table. The number of states is less than
2^(r+1), irrespective of the table entries. This construction concerns
nonuniform cost at an individual length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing
open Cslib.ForMathlib.List (listsUpTo mem_listsUpTo length_listsUpTo_lt_pow)

namespace Lookup

variable {r : ℕ} (L : Set (List Bool))

def nodes (r : ℕ) := (listsUpTo [false,true] r).toFinset

abbrev Node (r : ℕ) := ↥(nodes r)

theorem bound (r : ℕ) : Nat.card (Node r) < 2^(r+1) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact lt_of_le_of_lt (List.toFinset_card_le _) (length_listsUpTo_lt_pow
    (l := [false,true]) (by decide) r)

def node (r : ℕ) (x : List Bool) (h : x.length ≤ r) : Node r :=
  ⟨x,List.mem_toFinset.mpr (mem_listsUpTo.mpr
    ⟨h,fun b _ => by cases b <;> simp⟩)⟩

def answer (x : List Bool) : Action 0 Bool (Node r) :=
  ⟨0,Fin.elim0,some (MultiTapeTM.indicator L x),none⟩

def transition (q : Node r) (a : Option Bool) (_ : Fin 0 → Option Bool) :
    Action 0 Bool (Node r) :=
  match a with
  | none => answer L q.val
  | some b =>
    if h : q.val.length < r then
      ⟨1,Fin.elim0,none,some (node r (q.val ++ [b]) (by simp; omega))⟩
    else answer L (q.val ++ [b])

def tree (r : ℕ) : MultiTapeTM 0 Bool (Node r) :=
  ofTr (node r [] (Nat.zero_le r)) (transition L)

def visit (r : ℕ) (x : List Bool) (i : ℕ) := (tree L r).runFrom ((tree L r).initCfg x) i

theorem step {x : List Bool} {q : Node r} {i : ℕ}
    (hq : (visit L r x i).state = some q) :
    visit L r x (i+1) = (transition L q (visit L r x i).inputSymbol
      (visit L r x i).workTapeSymbols).apply (visit L r x i) := by
  unfold visit at hq ⊢
  rw [runFrom_succ,step_of_state (tm := tree L r) hq]
  simp only [tree,tr_ofTr]

theorem at_prefix (x : List Bool) {i : ℕ} (hi : i ≤ r) (hx : i ≤ x.length) :
    (visit L r x i).state = some (node r (x.take i) (by simp; omega)) ∧
    (visit L r x i).inputPos.val = i+1 ∧ (visit L r x i).output = [] := by
  induction i with
  | zero =>
    refine ⟨rfl,?_,rfl⟩
    exact (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  | succ i ih =>
    obtain ⟨hq,hp,ho⟩ := ih (by omega) (by omega)
    have hs := inputSymbolInner (cfg := visit L r x i) i (by omega) hx
    rw [step L hq,hs]
    have hu : (x.take i).length < r := by simp; omega
    simp only [transition,node,hu,↓reduceDIte,Action.apply,ho,Option.toList_none,List.append_nil]
    refine ⟨congrArg some (Subtype.ext (List.take_succ_eq_append_getElem hx).symm),?_,trivial⟩
    rw [show (1 : SignType) = .pos from rfl,moveInputPos_pos_of_ne_right _ (by omega)]
    simp [hp]

end Lookup

end QGCT.Catalog.Split
