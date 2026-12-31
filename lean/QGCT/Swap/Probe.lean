module

public import QGCT.Triples.Transfer
public import QGCT.Anchors.Robust

/-!
# A fixed pair of addresses probes parity through a shared suffix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

open QGCT.Triples.Front (select head head_eval)
open QGCT.Triples (address)

def stop (d : ℕ) : Formula :=
  [[(parity d 0,false),(0,true)],[(parity d d,true),(2,true)]]
def prefixForm (d : ℕ) (i : ℕ) := head i ++ stop d
def record (v : BitString d) (i : ℕ) :=
  (prefixForm d i ++ Anchors.fixedBits v) ++ Anchors.links d
def expand (v : BitString d) (i : ℕ) := (record v i).relabel (address (width d))
def word (v : BitString d) (i : ℕ) := encCNF (expand v i)

theorem eval_stop {τ : ℕ → Bool} (h₀ : τ 0 = false) (d : ℕ) :
    CNF.eval τ (stop d) = true ↔
      τ (parity d 0) = false ∧ (τ (parity d d) = true ∨ τ 2 = true) := by
  simp only [stop,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk,h₀]
  simp

theorem record_iff (v : BitString d) (i : ℕ) (τ : ℕ → Bool) :
    CNF.eval τ (record v i) = true ↔
      τ 0 = false ∧ τ 1 = true ∧ τ 4 = false ∧ τ i = false ∧
      τ (parity d 0) = false ∧ (τ (parity d d) = true ∨ τ 2 = true) ∧
      (∀ j : Fin d, τ (data d j) = v j) ∧ CNF.eval τ (Anchors.links d) = true := by
  simp only [record,prefixForm,CNF.eval_append,Bool.and_eq_true,head_eval]
  by_cases h₀ : τ 0 = false
  · rw [eval_stop h₀]
    by_cases h : τ (parity d 0) = false
    · rw [Anchors.eval_fixed τ v h]
      tauto
    tauto
  tauto
end QGCT.Swap
