module

public import QGCT.Anchors.Persistence

/-!
# Two control signs and an ordered ternary suffix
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

/-- Three switches use names 0, 1, 2. Tag names are 3 modulo 4.
The two indicators for a variable are 0 and 1 modulo 4, starting at 8. Name 4 is reserved for an address control. -/
def slot (i : ℕ) := 4*i + 3
def lamp (i : ℕ) (b : Bool) := 4*i + if b then 8 else 9
def light (a : Term) : Term := (lamp a.1 a.2,true)
def lock (i : ℕ) : Clause ℕ := [(2,true),(lamp i true,false),(lamp i false,false)]
def body (φ : Formula) : Formula := φ.map (List.map light) ++ φ.vars.map lock

def pins (m j : ℕ) : Formula :=
  (List.range m).map fun i => [(slot i,j.testBit i),(0,true)]
/-- The three variable signs are 100, 010, 001 at the low, middle and high
vertices. Their last two positions share a name. The middle clause is
satisfied by the forced value of variable 0. -/
def frame (a b : Bool) : Formula :=
  [[(0,false),(1,true)],[(0,false),(1,false)],[(0,true),(1,true)],
   [(0,!a),(1,false)],[(2,a && !b),(0,false)],[(2,b),(0,true)]]
def size (φ : Formula) := (encCNF φ).length
def record (φ : Formula) (j : ℕ) (a b : Bool) :=
  (pins (size φ) j ++ frame a b) ++ body φ
def address (m v : ℕ) := 2^(m+4) + v
def expand (φ : Formula) (j : ℕ) (a b : Bool) :=
  (record φ j a b).relabel (address (size φ))
def word (φ : Formula) (j : ℕ) (a b : Bool) := encCNF (expand φ j a b)

theorem frame_eval (τ : ℕ → Bool) (a b : Bool) :
    CNF.eval τ (frame a b) = true ↔
      τ 0 = false ∧ τ 1 = true ∧ a = true ∧ τ 2 = b := by
  simp only [frame,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases τ 0 <;> cases τ 1 <;> cases a <;> cases τ 2 <;> cases b <;> decide

theorem pins_eval {τ : ℕ → Bool} (h : τ 0 = false) (m j : ℕ) :
    CNF.eval τ (pins m j) = true ↔ ∀ i < m, τ (slot i) = j.testBit i := by
  simp only [pins,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_range,
    Clause.eval_cons,Clause.eval_nil,Literal.eval_mk,h]
  simp

theorem body_eval (φ : Formula) (τ : ℕ → Bool) :
    CNF.eval τ (body φ) = true ↔
    (∀ C ∈ φ, ∃ a ∈ C, τ (lamp a.1 a.2) = true) ∧
    (∀ v ∈ φ.vars, τ 2 = true ∨ τ (lamp v true) = false ∨ τ (lamp v false) = false) := by
  rw [body,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff,
    List.forall_mem_map,List.forall_mem_map]
  refine and_congr ?_ ?_
  · refine forall_congr' fun C => forall_congr' fun _ => ?_
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l,hl,he⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact ⟨a,ha,he⟩
    rintro ⟨a,ha,he⟩
    exact ⟨light a,List.mem_map_of_mem ha,he⟩
  simp only [lock,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  simp

theorem record_eval (φ : Formula) (τ : ℕ → Bool) (j : ℕ) (a b : Bool) :
    CNF.eval τ (record φ j a b) = true ↔
    τ 0 = false ∧ τ 1 = true ∧ a = true ∧ τ 2 = b ∧
    (∀ i < size φ, τ (slot i) = j.testBit i) ∧ CNF.eval τ (body φ) = true := by
  simp only [record,CNF.eval_append,Bool.and_eq_true,frame_eval]
  by_cases h : τ 0 = false
  · rw [pins_eval h]
    tauto
  tauto
end QGCT.Triples
