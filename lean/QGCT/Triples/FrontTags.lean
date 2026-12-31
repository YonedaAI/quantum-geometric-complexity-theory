module

public import QGCT.Triples.Control

/-!
# Independent address tests share the same witness basis at every tag
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

namespace Front
variable {m i j : ℕ} {a b c e : Bool} {φ : Formula}

theorem names (φ : Formula) (i j : ℕ) (a b : Bool) :
    (expand φ i a b).vars = (expand φ j a b).vars := by
  rw [expand,expand,CNF.vars_relabel,CNF.vars_relabel]
  have ha (A B : Formula) : (A ++ B).vars = A.vars ++ B.vars := by simp [CNF.vars]
  simp only [record,ha]
  have he : (pins (size φ) i).vars = (pins (size φ) j).vars := by
    unfold pins CNF.vars
    induction List.range (size φ) with
    | nil => rfl
    | cons u t ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  rw [he]

theorem tag_read {w : BitString n} (h : Relay.row n (word φ j a b) w = true)
    (k : ℕ) (hk : k < size φ) :
    SAT.assignment (expand φ j a b) (List.ofFn w) (address (size φ) (slot k)) =
      j.testBit k := by
  change CNF.eval (SAT.assignment (cnfDecoder.decode (word φ j a b)) (List.ofFn w))
    (cnfDecoder.decode (word φ j a b)) = true at h
  rw [word,cnfDecoder.decode_enc,expand,CNF.eval_relabel,record_eval] at h
  exact h.2.2.2.2.1 k hk

theorem disjoint {w : BitString n} (hi : i < 2^size φ) (hj : j < 2^size φ)
    (hu : Relay.row n (word φ i a b) w = true)
    (hv : Relay.row n (word φ j a b) w = true) : i = j := by
  apply tag_injective hi hj
  intro k hk
  rw [← tag_read hu k hk,← tag_read hv k hk,SAT.assignment,SAT.assignment,names φ i j a b]

theorem unique (hi : i < 2^m) (hj : j < 2^m)
    (hu : Anchors.Keeps (start m i a b) x) (hv : Anchors.Keeps (start m j c e) x) : i = j := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  have he := congrArg cnfDecoder.decode (hs.symm.trans ht)
  simp only [cnfDecoder.decode_enc,start,List.append_assoc] at he
  exact permanent hi hj (congrArg encCNF (List.append_inj_right he (by simp [CNF.relabel,head])))

end Front

def addresses : Test where
  word := Front.word
  start := Front.start
  time := Front.word_time
  layout φ i a b := by rw [Front.word,Front.split]
  shape := Front.reg_start
  length := Front.word_length
  low := Front.low
  middle := Front.middle
  high := Front.high
  slide φ i := by
    obtain ⟨h₁,h₂,h₃⟩ := Front.located φ i
    exact ⟨h₁.shift,h₂.shift,h₃.shift⟩
  unique := Front.unique
  disjoint := Front.disjoint
end QGCT.Triples
