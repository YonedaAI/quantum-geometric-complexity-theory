module

public import QGCT.Quantum.SatTraceBasic

/-!
# Independent sign positions in the exact SAT bitstring
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

abbrev Cell (n k : ℕ) := Bool ⊕ Wire n k

/-- A delimiter at the template level. -/
def frame (l : List (Cell n k)) : List (Cell n k) :=
  l.flatMap (fun c => [.inl true,c]) ++ [.inl false]

def read (s : Signs n k) : Cell n k → Bool := Sum.elim id s

def variableAt : Cell n k → Option (Wire n k) := Sum.elim (fun _ => none) some

def visible (l : List (Cell n k)) := l.filterMap variableAt

lemma read_frame (s : Signs n k) (l : List (Cell n k)) :
    (frame l).map (read s) = delimit (l.map (read s)) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change true :: read s c :: (frame l).map (read s) = _
    rw [ih]
    rfl

lemma visible_frame (l : List (Cell n k)) : visible (frame l) = visible l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c with
    | inl b => exact ih
    | inr w => exact congrArg (fun l => w :: l) ih

lemma visible_fixed (x : List Bool) :
    visible (n:=n) (k:=k) (x.map Sum.inl) = [] := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

def block (w : Wire n k) : List (Cell n k) :=
  frame (frame ((delimit (encNat w.toNat)).map Sum.inl ++ [.inr w]))

lemma visible_block (w : Wire n k) : visible (block w) = [w] := by
  rw [block,visible_frame,visible_frame,visible,List.filterMap_append]
  rw [show ((delimit (encNat w.toNat)).map Sum.inl : List (Cell n k)).filterMap variableAt = []
    from visible_fixed _]
  rfl

lemma read_block (s : Signs n k) (w : Wire n k) :
    (block w).map (read s) = encCNF [[(w.toNat,s w)]] := by
  rw [block,read_frame,read_frame,List.map_append,List.map_map]
  have e : read s ∘ Sum.inl = id := rfl
  rw [e,List.map_id]
  simp [encCNF,read]

def layout (p : Program signature n k) : List (Cell n k) :=
  univ.toList.flatMap block ++ (encCNF (tseitinCNF n p.code)).map Sum.inl

/-- The word is a genuine subcube, with a single independent position for each sign. -/
theorem visible_layout (p : Program signature n k) :
    visible (layout p) = univ.toList := by
  have h (l : List (Wire n k)) : visible (l.flatMap block) = l := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons,visible,List.filterMap_append]
      change visible (block w) ++ visible (l.flatMap block) = _
      rw [visible_block,ih]
      rfl
  rw [layout,visible,List.filterMap_append]
  change visible _ ++ visible _ = _
  rw [h,visible_fixed,List.append_nil]

theorem read_layout (p : Program signature n k) (s : Signs n k) :
    (layout p).map (read s) = encCNF (formula p s) := by
  have h (l : List (Wire n k)) : (l.flatMap block).map (read s) =
      encCNF (l.map fun w => [(w.toNat,s w)]) := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons,List.map_append,read_block,ih]
      simp [encCNF]
  rw [layout,List.map_append,h,List.map_map,show read s ∘ Sum.inl = id from rfl,List.map_id]
  simp [formula,pins,encCNF]

/-- Length of the concrete SAT slice. -/
def width (p : Program signature n k) := (layout p).length

def word (p : Program signature n k) (s : Signs n k) : BitString (width p) :=
  fun i => read s ((layout p).get i)

lemma word_list (p : Program signature n k) (s : Signs n k) :
    List.ofFn (word p s) = encCNF (formula p s) := by
  rw [← read_layout]
  refine List.ext_getElem ?_ fun _ _ _ => ?_
  · rw [List.length_ofFn,List.length_map]
    rfl
  · rw [List.getElem_ofFn,List.getElem_map]
    rfl

/-- SAT restricted to independent sign bits is the graph of the complete trace. -/
theorem slice_iff (p : Program signature n k) (s : Signs n k) :
    Prefix.sat.language.slice (width p) (word p s) = true ↔ ∃ x, trace p x = s := by
  rw [Language.slice_eq_true_iff,word_list,sat_iff]

end QGCT.Quantum.SatTrace
