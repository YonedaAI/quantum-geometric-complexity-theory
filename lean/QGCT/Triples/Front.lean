module

public import QGCT.Triples.Assignment
public import QGCT.Triples.Width

/-!
# One address at the start of the word selects the vertex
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
variable {φ : Formula}

def select (a b : Bool) : ℕ := if a then (if b then 4 else 2) else 1
def head (i : ℕ) : Formula :=
  [[(i,false),(0,true)],[(0,false),(1,true)],[(0,false),(1,false)],[(0,true),(1,true)],
    [(4,false),(0,true)],[(4,false),(1,false)]]
def record (φ : Formula) (j : ℕ) (a b : Bool) :=
  (head (select a b) ++ pins (size φ) j) ++ body φ
def expand (φ : Formula) (j : ℕ) (a b : Bool) :=
  (record φ j a b).relabel (address (size φ))
def word (φ : Formula) (j : ℕ) (a b : Bool) := encCNF (expand φ j a b)
def start (m j : ℕ) (a b : Bool) :=
  (head (select a b)).relabel (address m) ++ tag m j

theorem split (φ : Formula) (j : ℕ) (a b : Bool) :
    expand φ j a b = start (size φ) j a b ++ tail φ := by
  simp only [expand,record,start,tag,tail,CNF.relabel,List.map_append]

theorem head_eval (τ : ℕ → Bool) (i : ℕ) :
    CNF.eval τ (head i) = true ↔
      τ 0 = false ∧ τ 1 = true ∧ τ 4 = false ∧ τ i = false := by
  simp only [head,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases τ 0 <;> cases τ 1 <;> cases τ 4 <;> cases τ i <;> decide

theorem record_eval (φ : Formula) (τ : ℕ → Bool) (j : ℕ) (a b : Bool) :
    CNF.eval τ (record φ j a b) = true ↔
    τ 0 = false ∧ τ 1 = true ∧ τ 4 = false ∧ τ (select a b) = false ∧
    (∀ i < size φ, τ (slot i) = j.testBit i) ∧ CNF.eval τ (body φ) = true := by
  simp only [record,CNF.eval_append,Bool.and_eq_true,head_eval]
  by_cases h : τ 0 = false
  · rw [pins_eval h]
    tauto
  tauto

theorem reads (φ : Formula) (j : ℕ) (a b : Bool) :
    word φ j a b ∈ sat.language ↔ (record φ j a b).Satisfiable := by
  rw [word,semantics,decode]
  exact CNF.satisfiable_relabel (f:=address (size φ)) (addr_inj _) _

theorem low (φ : Formula) (j : ℕ) : word φ j false false ∉ sat.language := by
  rw [reads]
  rintro ⟨τ,h⟩
  obtain ⟨_,hu,_,hv,_⟩ := (record_eval ..).mp h
  exact Bool.false_ne_true (hv.symm.trans hu)

theorem middle (φ : Formula) (j : ℕ) :
    word φ j true false ∈ sat.language ↔ φ.Satisfiable := by
  rw [reads]
  constructor
  · rintro ⟨τ,h⟩
    obtain ⟨h₀,h₁,_,h₂,hp,ht⟩ := (record_eval ..).mp h
    exact lamp_bound ((Triples.record_eval φ τ j true false).mpr ⟨h₀,h₁,rfl,h₂,hp,ht⟩)
  rintro ⟨τ,h⟩
  have hu : CNF.eval (witness τ j false) (Triples.record φ j true false) = true := by
    refine witness_eval j fun C hc => ?_
    obtain ⟨a,ha,he⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp h C hc)
    exact ⟨a,ha,.inr he⟩
  exact ⟨_,(record_eval ..).mpr ⟨rfl,rfl,rfl,rfl,((Triples.record_eval ..).mp hu).2.2.2.2⟩⟩

theorem high (h : φ.IsExactThreeDistinct) (j : ℕ) :
    word φ j true true ∈ sat.language := by
  rw [reads]
  have hu : CNF.eval (witness (fun _ => true) j true) (Triples.record φ j true true) = true := by
    refine witness_eval j fun C hc => ?_
    obtain ⟨a,b,c,rfl⟩ := three (h C hc).1
    exact ⟨a,List.mem_cons_self,.inl rfl⟩
  exact ⟨_,(record_eval ..).mpr ⟨rfl,rfl,rfl,rfl,((Triples.record_eval ..).mp hu).2.2.2.2⟩⟩
end Front
end QGCT.Triples
