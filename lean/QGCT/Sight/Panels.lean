module

public import QGCT.Catalog.SATTwin
public import QGCT.Access.Oracle

/-!
# A family of genuine SAT encodings with disjoint witness supports
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Sight

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Catalog.Split
variable {n : ℕ}

def units (z : BitString n) : CNF ℕ :=
  (List.ofFn fun i => (i.val,z i)).map fun a => [a]

/-- The public control is the sign on one further occurrence of the first variable. -/
def panel (z : BitString (n+1)) (b : Bool) := units z ++ atom 0 b
def word (z : BitString (n+1)) (b : Bool) := encCNF (panel z b)

theorem units_flat (z : BitString n) :
    (units z).flatten = List.ofFn (fun i => (i.val,z i)) := by
  suffices ∀ l : List (Literal ℕ), (l.map (fun a => [a])).flatten = l from this _
  intro l
  induction l <;> simp_all

theorem panel_vars (z : BitString (n+1)) (b : Bool) :
    (panel z b).vars = List.ofFn (fun i : Fin (n+1) => i.val) ++ [0] := by
  rw [CNF.vars,panel,List.flatten_append,units_flat,List.map_append,List.map_ofFn]
  rfl

theorem assignment (z : BitString (n+1)) (b : Bool) (w : List Bool) (i : Fin (n+1)) :
    SAT.assignment (panel z b) w i.val = w.getD i.val false := by
  let u := List.ofFn fun i : Fin (n+1) => i.val
  have hn : u.Nodup := List.nodup_ofFn.mpr Fin.val_injective
  have hi : i.val ∈ u := List.mem_ofFn.mpr ⟨i,rfl⟩
  have he := hn.idxOf_getElem i.val (by simpa only [u,List.length_ofFn] using i.isLt)
  simp only [u,List.getElem_ofFn] at he
  rw [SAT.assignment,panel_vars,List.idxOf_append_of_mem hi,he]

theorem units_ok (z : BitString n) (τ : ℕ → Bool) :
    (units z).eval τ = true ↔ ∀ i, τ i.val = z i := by
  rw [CNF.eval_eq_true_iff]
  simp [units,List.mem_ofFn,Clause.eval,Literal.eval]

theorem panel_ok (z : BitString (n+1)) (b : Bool) (τ : ℕ → Bool) :
    (panel z b).eval τ = true ↔ b = z 0 ∧ ∀ i, τ i.val = z i := by
  rw [panel,CNF.eval_append,Bool.and_eq_true,units_ok,eval_atom]
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨hb.symm.trans (h 0),h⟩
  rintro ⟨rfl,h⟩
  exact ⟨h,h 0⟩

theorem singleton (z : BitString (n+1)) (b : Bool) :
    Singletons (cnfDecoder.decode (word z b)) := by
  rw [word,cnfDecoder.decode_enc]
  intro c hc
  simp only [panel,units,atom,List.mem_append,List.mem_map,List.mem_singleton] at hc
  rcases hc with ⟨l,_,rfl⟩ | rfl <;> simp
end QGCT.Sight
