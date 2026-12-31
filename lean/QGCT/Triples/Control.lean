module

public import QGCT.Triples.Fixed
public import QGCT.Triples.Tags
public import QGCT.Anchors.Descent

/-!
# Control families sharing a ternary suffix and a protected binary prefix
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

/-- Abstracting only the first binary clauses lets us use the same
counting, deletion and measurement arguments for two different actions. -/
structure Test where
  word : Formula → ℕ → Bool → Bool → Word
  start : ℕ → ℕ → Bool → Bool → Formula
  time : ∀ a b, ComputableInPolyTime
    (fun p : Formula × ℕ => word p.1 p.2 a b) (encProd encCNF encUnary) encBits
  layout : ∀ φ i a b, word φ i a b = encCNF (start (size φ) i a b ++ tail φ)
  shape : ∀ m i a b, Regular (m+5) 2 (start m i a b)
  length : ∀ {φ : Formula}, φ.IsExactThreeDistinct → ∀ i a b, (word φ i a b).length = span φ
  low : ∀ φ i, word φ i false false ∉ sat.language
  middle : ∀ φ i, word φ i true false ∈ sat.language ↔ φ.Satisfiable
  high : ∀ {φ : Formula}, φ.IsExactThreeDistinct → ∀ i, word φ i true true ∈ sat.language
  slide : ∀ φ i, Shift (word φ i true false) (word φ i false false) ∧
    Shift (word φ i true true) (word φ i true false) ∧
    Shift (word φ i true true) (word φ i false false)
  unique : ∀ {m i j : ℕ} {a b c e : Bool} {x : Word}, i < 2^m → j < 2^m →
    Anchors.Keeps (start m i a b) x → Anchors.Keeps (start m j c e) x → i = j
  disjoint : ∀ {φ : Formula} {i j n : ℕ} {a b : Bool} {w : BitString n},
    i < 2^size φ → j < 2^size φ →
    Relay.row n (word φ i a b) w = true → Relay.row n (word φ j a b) w = true → i = j

def signs : Test where
  word := word
  start := start
  time := word_time
  layout φ i a b := by rw [word,split]
  shape := reg_start
  length := word_length
  low := low
  middle := middle
  high := high
  slide φ i := ⟨lower_edge φ i,upper_edge φ i,long_edge φ i⟩
  unique := by
    rintro m i j a b c e x hi hj ⟨s,hs⟩ ⟨t,ht⟩
    simp only [start,List.append_assoc] at hs ht
    exact permanent hi hj (hs.symm.trans ht)
  disjoint := fun hi hj => disjoint hi hj
end QGCT.Triples
