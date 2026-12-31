module

public import QGCT.Cycles.SatCloudProfile

/-!
# Two canonical control signs on an arbitrary raw input

A common variable is pinned false three times. Only the two later
signs are varied. All four formulas are canonical when the raw input
is canonical, even at target lengths requiring nontrivial padding.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Control

namespace Square

open QGCT.Catalog.Split (Name number shape digits cells ending)

def space (b r : ℕ) := reserve b r + (8*b+19)

def box (b n : ℕ) (j : Fin q) (z : BitString r) (x : Word) (u v : Bool) :=
  label b n j z u (encCNF (atom (block b (r+1) j 0) v) ++ x)

variable {x : Word} {j : Fin q}

theorem guard_length (j : Fin q) (v : Bool) (hb : q*(r+1) ≤ 2^b) :
    (encCNF (atom (block b (r+1) j 0) v)).length = 8*b+19 := by
  obtain ⟨i,hi⟩ := index (j := j) hb
  rw [hi,atom_length,QGCT.Catalog.Split.number_length]
  omega

theorem box_length (j : Fin q) (z : BitString r) (x : Word) (u v : Bool)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n) :
    (box b n j z x u v).length = n := by
  apply label_length _ _ _ _ hb
  rw [List.length_append,guard_length j v hb]
  unfold space at hn
  exact le_trans (le_of_eq (by ring)) hn

theorem box_valid (b n : ℕ) (j : Fin q) (z : BitString r) (u v : Bool)
    (hx : Canonical x) : Canonical (box b n j z x u v) := by
  apply canonical
  obtain ⟨φ,rfl⟩ := hx
  exact ⟨_,(concat _ _).symm⟩

theorem box_truth (b n : ℕ) (j : Fin q) (z : BitString r) (x : Word) (u v : Bool) :
    box b n j z x u v ∈ sat.language ↔ u = false ∧ v = false ∧
      encCNF (units (block b (r+1) j) (mark z)) ++ x ∈ sat.language := by
  rw [box,label,ctrl_truth,semantics,semantics,read_prefix,read_prefix,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,units,eval_series,eval_atom]
  constructor
  · rintro ⟨hu,τ,hτ,hv,he⟩
    exact ⟨hu,hv.symm.trans (hτ 0),τ,hτ,he⟩
  rintro ⟨hu,rfl,τ,hτ,he⟩
  exact ⟨hu,τ,hτ,hτ 0,he⟩

theorem box_fresh (z : BitString r) (u v : Bool)
    (hj : j ∉ collisions b (r+1) q x) :
    box b n j z x u v ∈ sat.language ↔ u = false ∧ v = false ∧ x ∈ sat.language := by
  rw [box_truth,fresh_units (block_inj ..)]
  exact fun i hi => hj (mem_filter.mpr ⟨mem_univ _,i,hi⟩)

theorem box_layout (n : ℕ) (j : Fin q) (z : BitString r) (x : Word) (hb : q*(r+1) ≤ 2^b) :
    ∃ A B : Word, A.length = offset b r ∧
      ∀ u v, box b n j z x u v = A ++ u :: (B ++ v :: (true :: false :: false :: x)) := by
  obtain ⟨i,hi⟩ := index (j := j) hb
  let left := encCNF (units (block b (r+1) j) (mark z))
  let Q := cells (digits i) ++ tip
  let k := n - ((8*b+19+x.length)+(r+2)*(8*b+19))
  refine ⟨left ++ Q,[true,false,false] ++ (encCNF (pad k) ++ Q),?_,?_⟩
  · unfold left Q
    rw [List.length_append,block_length _ _ hb,List.length_append,
      QGCT.Catalog.Split.cells_length,QGCT.Catalog.Split.digits_length,
      show tip.length = 15 by rfl,offset]
    omega
  intro u v
  rw [box,label,ctrl,List.length_append,guard_length j v hb,hi,shape,shape,ending_eq,ending_eq]
  simp only [List.append_assoc,List.cons_append,List.nil_append,left,k,Q]

def last (n : ℕ) (x : Word) := n - (x.length+4)

theorem box_first (n : ℕ) (j : Fin q) (z : BitString r) (x : Word) (u v : Bool)
    (hb : q*(r+1) ≤ 2^b) :
    toggle (box b n j z x u v) (offset b r) = box b n j z x (!u) v :=
  label_switch _ _ _ _ hb u

theorem positions (hn : x.length + space b r ≤ n) :
    offset b r < last n x := by
  unfold offset last
  unfold space reserve at hn
  have he : (r+1)*(8*b+19)+8*b+15 + (x.length+4) < n := by
    nlinarith only [hn,Nat.zero_le b]
  omega

theorem box_last (j : Fin q) (z : BitString r) (x : Word) (u v : Bool)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n) :
    toggle (box b n j z x u v) (last n x) = box b n j z x u (!v) := by
  obtain ⟨A,B,_,hh⟩ := box_layout n j z x hb
  have hl := box_length j z x u v hb hn
  rw [hh u v,List.length_append,List.length_cons,List.length_append,
    List.length_cons,List.length_cons,List.length_cons,List.length_cons] at hl
  have ht : last n x = A.length + (u :: B).length := by
    rw [last,List.length_cons];omega
  rw [hh,hh,ht,toggle_append]
  change A ++ toggle ((u :: B) ++ v :: true :: false :: false :: x) (u :: B).length = _
  rw [← Nat.add_zero (u :: B).length,toggle_append]
  rfl

theorem box_injective {z w : BitString r} {u v : Bool} (hb : q*(r+1) ≤ 2^b)
    (hn : x.length + space b r ≤ n) (hj : j ∉ collisions b (r+1) q x)
    (hx : x ∈ sat.language)
    (hs : box b n j z x u v = box b n j w x u v) : z = w := by
  have h₁ : box b n j z x false v = box b n j w x false v := by
    cases u
    · exact hs
    simpa only [box_first n j z x true v hb,box_first n j w x true v hb,Bool.not_true] using
      congrArg (fun x => toggle x (offset b r)) hs
  have h₂ : box b n j z x false false = box b n j w x false false := by
    cases v
    · exact h₁
    simpa only [box_last j z x false true hb hn,box_last j w x false true hb hn,
      Bool.not_true] using congrArg (fun y => toggle y (last n x)) h₁
  obtain ⟨a,ha⟩ := (row_iff (box_length j z x false false hb hn)).mp
    ((box_fresh z false false hj).mpr ⟨rfl,rfl,hx⟩)
  exact ctrl_disjoint (block_inj ..) (block_inj ..) ha
    (show Relay.row n (box b n j w x false false) a = true by rwa [← h₂])

end Square

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
