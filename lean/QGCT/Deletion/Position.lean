module

public import QGCT.Deletion.Window

/-!
# Checking a pair of literal deletions at a given position
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

def atIndex (X Y Z : CNF ℕ) (i : ℕ) : Bool :=
  match X.drop i with
  | (a::b::s)::q => decide (Y = X.take i ++ (b::s)::q ∧ Z = X.take i ++ (a::s)::q)
  | _ => false

theorem atIndex_spec (X Y Z : CNF ℕ) :
    (List.range X.length).any (atIndex X Y Z) = true ↔
    ∃ (p q : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ),
      X = p ++ (a :: b :: s) :: q ∧ Y = p ++ (b :: s) :: q ∧ Z = p ++ (a :: s) :: q := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,_,h⟩
    unfold atIndex at h
    split at h
    · rename_i a b s q hd
      exact ⟨X.take i, q, a, b, s, by rw [← hd,List.take_append_drop],of_decide_eq_true h⟩
    exact False.elim (Bool.false_ne_true h)
  rintro ⟨p,q,a,b,s,rfl,rfl,rfl⟩
  refine ⟨p.length,by simp,?_⟩
  simp [atIndex]

def splits (x y z : Word) : Bool :=
  removes x y && removes x z &&
  (List.range (formula x).length).any (atIndex (formula x) (formula y) (formula z))

theorem splits_iff (x y z : Word) : splits x y z = true ↔ Split x y z := by
  simp only [splits,Bool.and_eq_true,removes_iff,atIndex_spec,Split,and_assoc]
end QGCT.Deletion
