module

public import QGCT.Triples.FrontShape
public import QGCT.Triples.Parity

/-!
# Three fixed 24-bit prefixes with literally the same suffix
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
open Catalog.Split (cells)

theorem digits (m : ℕ) {i : ℕ} (hi : i ≤ 4) :
    encNat (address m i) =
    BitString.lowBits 3 i ++ (List.replicate (m+1) false ++ [true]) := by
  have hu : i < 2^(m+4) := by
    have := Nat.two_pow_pos m
    rw [pow_add]
    omega
  have hh : encNat (address m i) =
      BitString.lowBits (m+4) i ++ [true] := Catalog.Split.encoded ⟨i,hu⟩
  rw [hh,← List.append_assoc]
  apply congrArg (· ++ [true])
  suffices ∀ k : ℕ, BitString.lowBits (k+3) i =
      BitString.lowBits 3 i ++ List.replicate k false from this (m+1)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h : i < 2^(k+3) :=
      lt_of_lt_of_le (show i < 2^3 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show k.succ+3=k+3+1 by omega, BitString.lowBits,List.range_succ,List.map_append,
      List.map_singleton,Nat.testBit_lt_two_pow h,← BitString.lowBits,ih,List.replicate_succ',
      List.append_assoc]

theorem cells_unit (x y : Word) :
    First.tag (delimit (delimit (x ++ y) ++ [false])) =
      cells x ++ First.tag (delimit (delimit y ++ [false])) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true :: true :: true :: true :: true :: true :: true :: b :: _ =
      true :: true :: true :: true :: true :: true :: true :: b :: _
    exact congrArg (fun v => true :: true :: true :: true :: true :: true :: true :: b :: v) ih

def startBits (i : ℕ) := cells (BitString.lowBits 3 i)

theorem bits_length (i : ℕ) : (startBits i).length = 24 := by simp [startBits]

theorem location (φ : Formula) (j : ℕ) :
    ∃ suffix : Word, ∀ a b, word φ j a b = startBits (select a b) ++ suffix := by
  have hh (a b : Bool) : select a b ≤ 4 := by cases a <;> cases b <;> decide
  have hu (a b : Bool) :
      unitWord (address (size φ) (select a b),false) =
      startBits (select a b) ++ First.tag (delimit (delimit
        (List.replicate (size φ+1) false ++ [true]) ++ [false])) := by
    rw [unitWord,token,Encoding.encProd_apply,digits _ (hh a b)]
    exact cells_unit _ _
  simp only [word,split,start,concat,head,CNF.relabel,List.map_cons,List.map_nil,
    Clause.relabel,Prod.map_apply,id_eq,clause_cons,cons_delimit,hu,List.append_assoc]
  exact ⟨_,fun _ _ => rfl⟩
end Front
end QGCT.Triples
