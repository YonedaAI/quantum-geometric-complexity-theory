module

public import QGCT.Prefix.Complete
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Explicit word pairs in the fixed binary SAT language

One positive and one negative unit clause compare two independently
varying names of equal bit length. Extra copies of a harmless positive
unit separate the two names by an arbitrarily long fixed middle word.
All lengths below are measured in the actual binary encoding.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

abbrev Name (d : ℕ) := Fin (2^d)

def number (i : Name d) := 2^d + i.val

theorem positive (i : Name d) : 0 < number i :=
  Nat.add_pos_left (by exact Nat.two_pow_pos _) _

theorem number_inj : Function.Injective (@number d) := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel he)

theorem number_length (i : Name d) : (encNat (number i)).length = d+1 := by
  rw [Encoding.encNat_apply,Nat.size_eq_bits_len]
  apply le_antisymm
  · rw [Nat.size_le,number,pow_succ]
    have := i.isLt
    omega
  rw [Nat.succ_le_iff,Nat.lt_size]
  exact Nat.le_add_right _ _

def atom (a : ℕ) (v : Bool) : CNF ℕ := [[(a,v)]]

def head (i : Name d) : List Bool := encCNF (atom (number i) true)
def tail (i : Name d) : List Bool := encCNF (atom (number i) false)

def pad (p : ℕ) : CNF ℕ := List.replicate p [(0,true)]

def middle (p : ℕ) : List Bool := encCNF (pad p)

theorem concat (φ ψ : CNF ℕ) : encCNF (φ ++ ψ) = encCNF φ ++ encCNF ψ := by
  simp [encCNF]

theorem atom_length (a : ℕ) (v : Bool) :
    (encCNF (atom a v)).length = 8*(encNat a).length + 11 := by
  simp [encCNF,atom]
  omega

@[simp] theorem head_length (i : Name d) : (head i).length = 8*d + 19 := by
  rw [head,atom_length,number_length]
  omega

@[simp] theorem tail_length (i : Name d) : (tail i).length = 8*d + 19 := by
  rw [tail,atom_length,number_length]
  omega

@[simp] theorem middle_length (p : ℕ) : (middle p).length = 11*p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he : pad (p+1) = atom 0 true ++ pad p := List.replicate_succ
    rw [middle,he,concat,List.length_append,atom_length,← middle,ih]
    have : (encNat 0).length = 0 := rfl
    omega

def sample (p : ℕ) (i j : Name d) := head i ++ middle p ++ tail j

def span (d p : ℕ) := 16*d + 38 + 11*p

@[simp] theorem sample_length (p : ℕ) (i j : Name d) :
    (sample p i j).length = span d p := by
  simp [sample,span]
  omega

theorem eval_atom (τ : ℕ → Bool) (a : ℕ) (v : Bool) :
    (atom a v).eval τ = true ↔ τ a = v := by
  simp [atom]

theorem eval_pad (τ : ℕ → Bool) (h : τ 0 = true) (p : ℕ) : (pad p).eval τ = true := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have he : pad (p+1) = atom 0 true ++ pad p := List.replicate_succ
    rw [he,CNF.eval_append,ih,(eval_atom τ 0 true).mpr h]
    rfl

theorem decoded_sample (p : ℕ) (i j : Name d) :
    cnfDecoder.decode (sample p i j) = atom (number i) true ++ pad p ++ atom (number j) false := by
  unfold sample head tail middle
  rw [← concat,← concat,cnfDecoder.decode_enc]

theorem sample_sat (p : ℕ) (i j : Name d) :
    sample p i j ∈ sat.language ↔ i ≠ j := by
  rw [sat_language]
  change cnfDecoder.decode (sample p i j) ∈ SAT ↔ i ≠ j
  rw [decoded_sample,mem_SAT]
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true_iff,eval_atom]
  constructor
  · rintro ⟨τ,⟨hi,_⟩,hj⟩ rfl
    simp [hi] at hj
  intro h
  let τ : ℕ → Bool := fun a => decide (a ≠ number j)
  exact ⟨τ,⟨by simp [τ,number_inj.ne h],
    eval_pad _ (by simp [τ,(positive j).ne]) _⟩,by simp [τ]⟩

end QGCT.Catalog.Split
