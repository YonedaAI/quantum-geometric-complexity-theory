module

public import QGCT.Quantum.SatFlowLength

/-!
# The exact SAT input is a projection of the parity variables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM


variable {f : BitString b → Bool} {u : BitString (Count b)}

abbrev Cell (n : ℕ) := Bool ⊕ Fin n
abbrev Pattern (n : ℕ) := List (Cell n)

def read (x : BitString n) : Cell n → Bool := Sum.elim id x

def fill (x : BitString n) (w : Pattern n) := w.map (read x)

def frame (w : Pattern n) : Pattern n :=
  w.flatMap (fun c => [.inl true,c]) ++ [.inl false]

@[simp] lemma fill_frame (x : BitString n) (w : Pattern n) :
    fill x (frame w) = delimit (fill x w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change true :: read x c :: fill x (frame w) = _
    rw [ih]
    rfl

@[simp] lemma fill_append (x : BitString n) (v w : Pattern n) :
    fill x (v ++ w) = fill x v ++ fill x w := List.map_append ..

def plain (l : List Bool) : Pattern n := l.map Sum.inl

@[simp] lemma fill_plain (x : BitString n) (l : List Bool) :
    fill x (plain l) = l := by
  rw [fill,plain,List.map_map,show read x ∘ Sum.inl = id from rfl,List.map_id]

def digits (i : Fin (Rows b)) : Pattern (Count b) :=
  List.ofFn (fun j : Fin b => .inr (finProdFinEquiv (i,j))) ++ plain (8:ℕ).bits

@[simp] lemma fill_digits (u : BitString (Count b)) (i : Fin (Rows b)) :
    fill u (digits i) = encNat (address (row u i)) := by
  rw [digits,fill_append,fill_plain,Encoding.encNat_apply,address,tag_bits,fill,List.map_ofFn]
  rfl

def testClause (i : Fin (Rows b)) (v : Bool) : Pattern (Count b) :=
  frame (plain (delimit (encProd encNat encBool (i.val,v))) ++
    frame (frame (digits i) ++ plain [!v]))

lemma fill_clause (u : BitString (Count b)) (i : Fin (Rows b)) (v : Bool) :
    fill u (testClause i v) = encCNF [[(i.val,v),(address (row u i),!v)]] := by
  simp only [testClause,fill_frame,fill_append,fill_plain,fill_digits,encCNF,encList_cons,
    encList_nil,List.append_nil]
  rfl

def testPair (i : Fin (Rows b)) := testClause i true ++ testClause i false

lemma fill_pair (u : BitString (Count b)) (i : Fin (Rows b)) :
    fill u (testPair i) = encCNF (pair i.val (address (row u i))) := by
  rw [testPair,fill_append,fill_clause,fill_clause]
  simp [pair,encCNF]

def design (f : BitString b → Bool) : Pattern (Count b) :=
  univ.toList.flatMap testPair ++ plain (encCNF (fixed f))

theorem fill_design (f : BitString b → Bool) (u : BitString (Count b)) :
    fill u (design f) = encCNF (instanceCNF f u) := by
  have h (l : List (Fin (Rows b))) : fill u (l.flatMap testPair) =
      encCNF (l.flatMap fun i : Fin (Rows b) => pair i (address (row u i))) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,fill_append,fill_pair,ih,List.flatMap_cons]
      simp only [encCNF,encList_append]
  rw [design,fill_append,fill_plain,h,instanceCNF,queries,encCNF,encList_append]

lemma length_design (hb : 0 < b) (f : BitString b → Bool) :
    (design f).length ≤ 3000 * Count b := by
  have he := instance_length hb f (fun _ => false)
  rw [← fill_design,fill,List.length_map] at he
  exact he

def instantiate (w : Pattern n) (hw : w.length = L) (x : BitString n) : BitString L :=
  fun i => read x (w.get (Fin.cast hw.symm i))

lemma instance_list (w : Pattern n) (hw : w.length = L) (x : BitString n) :
    List.ofFn (instantiate w hw x) = fill x w := by
  subst L
  unfold fill
  refine List.ext_getElem ?_ fun _ _ _ => ?_
  · rw [List.length_ofFn,List.length_map]
  rw [List.getElem_ofFn,List.getElem_map]
  rfl

lemma projection (w : Pattern n) (hw : w.length = L) :
    Projection (instantiate w hw) := by
  intro i
  unfold instantiate
  cases w.get (Fin.cast hw.symm i) with
  | inl v => exact .inl ⟨v,fun _ => rfl⟩
  | inr j => exact .inr ⟨j,fun _ => rfl⟩

end QGCT.Quantum.SatFlow
