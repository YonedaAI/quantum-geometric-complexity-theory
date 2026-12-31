module

public import QGCT.Cycles.SatCloudWidth
public import QGCT.Consistency.Dichotomy

/-!
# A binary prefix that fixes a parity instance across every ternary deletion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

def pin (d i : ℕ) (a : Bool) : Formula := [[(data d i,a),(parity d 0,true)]]
def fixedBits (v : BitString d) := series (fun i : Fin d => pin d i (v i))
def guard (d : ℕ) : Formula :=
  [[(parity d 0,false),(parity d d,true)],
   [(parity d 0,false),(parity d d,false)],
   [(parity d 0,true),(parity d d,true)]]
def header (v : BitString d) := fixedBits v ++ guard d
def links (d : ℕ) := series (fun i : Fin d => link d i true)
def source (v : BitString d) := encCNF (header v ++ links d)

theorem eval_guard (τ : ℕ → Bool) (d : ℕ) : CNF.eval τ (guard d) = true ↔
    τ (parity d 0) = false ∧ τ (parity d d) = true := by
  simp only [guard,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval_mk]
  cases τ (parity d 0) <;> cases τ (parity d d) <;> decide

theorem eval_fixed (τ : ℕ → Bool) (v : BitString d) (h : τ (parity d 0) = false) :
    CNF.eval τ (fixedBits v) = true ↔ ∀ i : Fin d, τ (data d i) = v i := by
  simp [fixedBits,eval_series,pin,Clause.eval,Literal.eval,h]

theorem eval_source (v : BitString d) (τ : ℕ → Bool) :
    CNF.eval τ (header v ++ links d) = true ↔
      CNF.eval τ (chain (fun _ : Fin d => true)) = true ∧ CNF.eval τ (entries v) = true := by
  simp only [header,CNF.eval_append,Bool.and_eq_true,eval_guard,chain,eval_atom,
    entries,eval_series,links]
  by_cases h : τ (parity d 0) = false
  · rw [eval_fixed _ _ h]
    tauto
  tauto

theorem truth (v : BitString d) : source v ∈ sat.language ↔ bitParity v = true := by
  rw [source,semantics,decode]
  simp only [eval_source]
  let u : BitString d := fun _ => true
  have he : bitParity v = dotProduct u v := by
    simp [u,dotProduct,bitParity,Bool.mul_eq_and]
  rw [he]
  exact ⟨fun ⟨τ,ha,hb⟩ => necessary u v τ ha hb,fun h => ⟨assign u v,sufficient u v h⟩⟩
end QGCT.Anchors
