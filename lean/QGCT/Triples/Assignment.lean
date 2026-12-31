module

public import QGCT.Triples.Frame

/-!
# The forced answers on the three vertices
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

def witness (τ : ℕ → Bool) (j : ℕ) (b : Bool) (u : ℕ) :=
  if u < 3 ∨ u = 4 then (if u = 2 then b else decide (u = 1))
  else if u%4 = 3 then j.testBit (u/4)
  else b || (τ (u/4-2) == decide (u%4 = 0))

theorem witness_slot (τ : ℕ → Bool) (j : ℕ) (b : Bool) (i : ℕ) :
    witness τ j b (slot i) = j.testBit i := by
  unfold witness slot
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show (4*i+3)/4 = i by omega]

theorem witness_lamp (τ : ℕ → Bool) (j : ℕ) (b c : Bool) (i : ℕ) :
    witness τ j b (lamp i c) = (b || (τ i == c)) := by
  have h : ¬(lamp i c < 3 ∨ lamp i c = 4) ∧ lamp i c % 4 ≠ 3 ∧ lamp i c / 4 - 2 = i ∧
      decide (lamp i c % 4 = 0) = c := by
    cases c <;> simp [lamp] <;> omega
  rw [witness,ite_eq_right h.1,ite_eq_right h.2.1,h.2.2.1,h.2.2.2]

theorem witness_eval {φ : Formula} {τ : ℕ → Bool} (j : ℕ) {b : Bool}
    (h : ∀ C ∈ φ, ∃ a ∈ C, b = true ∨ τ a.1 = a.2) :
    CNF.eval (witness τ j b) (record φ j true b) = true := by
  rw [record_eval,body_eval]
  refine ⟨rfl,rfl,rfl,rfl,fun i _ => witness_slot ..,?_,?_⟩
  · intro C hc
    obtain ⟨a,ha,he⟩ := h C hc
    exact ⟨a,ha,by simpa [witness_lamp] using he⟩
  intro v _
  change b = true ∨ _ ∨ _
  rw [witness_lamp,witness_lamp]
  cases b <;> cases τ v <;> decide

theorem lamp_bound {φ : Formula} {τ : ℕ → Bool} {j : ℕ}
    (h : CNF.eval τ (record φ j true false) = true) : φ.Satisfiable := by
  obtain ⟨_,_,_,he,_,h⟩ := (record_eval ..).mp h
  obtain ⟨hp,hn⟩ := (body_eval ..).mp h
  refine ⟨fun v => τ (lamp v true),(CNF.eval_eq_true_iff ..).mpr fun C hc =>
    (Clause.eval_eq_true_iff ..).mpr ?_⟩
  obtain ⟨⟨v,b⟩,ha,hu⟩ := hp C hc
  refine ⟨(v,b),ha,?_⟩
  cases b
  · have hv : v ∈ φ.vars :=
      List.mem_map.mpr ⟨(v,false),List.mem_flatten.mpr ⟨C,hc,ha⟩,rfl⟩
    have hh := hn v hv
    simp only [he,Bool.false_eq_true,false_or] at hh
    exact hh.resolve_right (by simp [show τ (lamp v false) = true from hu])
  exact hu

theorem reads (φ : Formula) (j : ℕ) (a b : Bool) :
    word φ j a b ∈ sat.language ↔ (record φ j a b).Satisfiable := by
  rw [word,semantics,decode]
  exact CNF.satisfiable_relabel (f:=address (size φ))
    (fun _ _ he => Nat.add_left_cancel he) _

theorem low (φ : Formula) (j : ℕ) : word φ j false false ∉ sat.language := by
  rw [reads]
  rintro ⟨τ,h⟩
  exact Bool.false_ne_true ((record_eval ..).mp h).2.2.1

theorem middle (φ : Formula) (j : ℕ) :
    word φ j true false ∈ sat.language ↔ φ.Satisfiable := by
  rw [reads]
  constructor
  · rintro ⟨_,h⟩
    exact lamp_bound h
  rintro ⟨τ,h⟩
  refine ⟨witness τ j false,witness_eval j fun C hc => ?_⟩
  obtain ⟨a,ha,he⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp h C hc)
  exact ⟨a,ha,.inr he⟩

theorem high {φ : Formula} (h : φ.IsExactThreeDistinct) (j : ℕ) :
    word φ j true true ∈ sat.language := by
  rw [reads]
  refine ⟨witness (fun _ => true) j true,witness_eval j fun C hc => ?_⟩
  obtain ⟨a,b,c,rfl⟩ := three (h C hc).1
  exact ⟨a,List.mem_cons_self,.inl rfl⟩

end QGCT.Triples
