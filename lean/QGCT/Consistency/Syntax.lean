module

public import QGCT.Deletion.Executable
public import QGCT.Deletion.Robust
public import QGCT.Catalog.SATWords

/-!
# Canonical deletion at a fixed literal width

Deleting one literal from a clause with at least two literals is a
single contiguous deletion in the binary encoding. At a fixed name
width the two canonical children have the same length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

abbrev Formula := CNF ℕ
abbrev Term := Literal ℕ

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

def token (a : Term) := delimit (encProd encNat encBool a)

def code (C : Clause ℕ) := encList (encProd encNat encBool) C

def delta (n : ℕ) := 8*n+10

theorem decode (φ : Formula) : formula (encCNF φ) = φ := cnfDecoder.decode_enc _

theorem code_cons (a : Term) (C : Clause ℕ) : code (a::C) = token a ++ code C :=
  encList_cons _ _ _

theorem clause_cons (C : Clause ℕ) (φ : Formula) :
    encCNF (C::φ) = delimit (code C) ++ encCNF φ :=
  encList_cons _ _ _

theorem token_length (a : Term) : (token a).length = 4*(encNat a.1).length+5 := by
  rw [token,length_delimit,length_encProd]
  have h : (encBool a.2).length = 1 := rfl
  rw [h]
  omega

theorem token_cut (a : Term) (s : Word) : Cut (token a ++ s) s := by
  refine ⟨[],token a,s,?_,rfl,rfl⟩
  have h := token_length a
  intro he
  simp [he] at h

theorem in_clause (φ ψ : Formula) (h : Cut (code A) (code B)) :
    Cut (encCNF (φ ++ A::ψ)) (encCNF (φ ++ B::ψ)) := by
  rw [Catalog.Split.concat,Catalog.Split.concat,clause_cons,clause_cons]
  exact (((h.tagged.after [false]).after (encCNF ψ)).before (encCNF φ))

theorem erase (φ ψ : Formula) (a : Term) (s t : Clause ℕ) :
    Cut (encCNF (φ ++ (s ++ a::t)::ψ)) (encCNF (φ ++ (s ++ t)::ψ)) := by
  apply in_clause
  have hc (u v : Clause ℕ) : code (u ++ v) = code u ++ code v := by simp [code]
  rw [hc,hc,code_cons]
  exact (token_cut _ _).before _

theorem decrease (φ ψ : Formula) (a : Term) (s t : Clause ℕ)
    (ha : (encNat a.1).length = n) :
    (encCNF (φ ++ (s ++ t)::ψ)).length + delta n =
      (encCNF (φ ++ (s ++ a::t)::ψ)).length := by
  have hc (u v : Clause ℕ) : code (u ++ v) = code u ++ code v := by simp [code]
  simp only [Catalog.Split.concat,clause_cons,List.length_append,length_delimit,
    hc,code_cons,token_length,ha,delta]
  omega

theorem canonical (φ ψ : Formula) (a b : Term) (C : Clause ℕ) :
    Deletion.Split (encCNF (φ ++ (a::b::C)::ψ))
      (encCNF (φ ++ (b::C)::ψ)) (encCNF (φ ++ (a::C)::ψ)) :=
  ⟨erase φ ψ a [] _,erase φ ψ b [a] C,φ,ψ,a,b,C,decode _,decode _,decode _⟩

theorem distinct (φ ψ : Formula) (C : Clause ℕ) (h : a ≠ b') :
    encCNF (φ ++ (b'::C)::ψ) ≠ encCNF (φ ++ (a::C)::ψ) := by
  intro he
  have ht := encCNF.injective he
  simp only [List.append_cancel_left_eq,List.cons.injEq] at ht
  exact h ht.1.1.symm


end QGCT.Consistency
