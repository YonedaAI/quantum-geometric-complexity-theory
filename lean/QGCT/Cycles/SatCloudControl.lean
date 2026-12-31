module

public import QGCT.Cycles.SatCloudCanonical
public import QGCT.Catalog.SATCells

/-!
# The common raw position of the control sign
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

open QGCT.Catalog.Split (Name number shape digits cells ending)

def tip := (ending false).take 15

theorem ending_eq (d : Bool) : ending d = tip ++ [d,true,false,false] := by
  cases d <;> rfl

def offset (b r : ℕ) := (r+1)*(8*b+19)+8*b+15

def reserve (b r : ℕ) := (r+2)*(8*b+19) + 620

def label (b n : ℕ) (j : Fin q) (z : BitString r) (d : Bool) (x : Word) :=
  ctrl (block b (r+1) j) z d (n - (x.length+(r+2)*(8*b+19))) x

theorem index {j : Fin q} (h : q*(r+1) ≤ 2^b) :
    ∃ i : Name b, block b (r+1) j 0 = number i := by
  have ht := Nat.mul_le_mul_right (r+1) j.isLt
  rw [Nat.succ_mul] at ht
  exact ⟨⟨j.val*(r+1),by omega⟩,rfl⟩

theorem location (n : ℕ) (j : Fin q) (z : BitString r) (x : Word)
    (h : q*(r+1) ≤ 2^b) :
    ∃ A B : Word, A.length = offset b r ∧
      ∀ d, label b n j z d x = A ++ d :: (B ++ x) := by
  obtain ⟨i,hi⟩ := index (j := j) h
  let left := encCNF (units (block b (r+1) j) (mark z))
  let k := n - (x.length+(r+2)*(8*b+19))
  refine ⟨left ++ (cells (digits i) ++ tip),[true,false,false] ++ encCNF (pad k),?_,?_⟩
  · unfold left
    rw [List.length_append,block_length _ _ h,List.length_append,
      QGCT.Catalog.Split.cells_length,QGCT.Catalog.Split.digits_length,
      show tip.length = 15 by rfl,offset]
    omega
  intro d
  rw [label,ctrl,hi,shape,ending_eq]
  simp only [List.append_assoc,List.cons_append,List.nil_append,left,k]

theorem label_length (j : Fin q) (z : BitString r) (d : Bool) (x : Word)
    (h : q*(r+1) ≤ 2^b) (hn : x.length+reserve b r ≤ n) :
    (label b n j z d x).length = n := by
  obtain ⟨i,hi⟩ := index (j := j) h
  unfold reserve at hn
  rw [← add_assoc] at hn
  have hpad : 620 ≤ n - (x.length+(r+2)*(8*b+19)) :=
    Nat.le_sub_of_add_le (by rw [add_comm];exact hn)
  rw [label,ctrl,List.length_append,block_length _ _ h,List.length_append,
    hi,atom_length,QGCT.Catalog.Split.number_length,List.length_append,
    pad_length hpad]
  have ht := (Nat.le_add_right (x.length+(r+2)*(8*b+19)) 620).trans hn
  nlinarith only [Nat.sub_add_cancel ht]

theorem label_yes {j : Fin q} (z : BitString r) {x : Word}
    (hj : j ∉ collisions b (r+1) q x) :
    label b n j z false x ∈ sat.language ↔ x ∈ sat.language :=
  ctrl_fresh (block_inj ..) z _ fun i hi => hj (mem_filter.mpr ⟨mem_univ _,i,hi⟩)

theorem label_no (b n : ℕ) (j : Fin q) (z : BitString r) (x : Word) :
    label b n j z true x ∉ sat.language := ctrl_dark _ _ _ _

theorem label_switch (n : ℕ) (j : Fin q) (z : BitString r) (x : Word)
    (h : q*(r+1) ≤ 2^b) (d : Bool) :
    toggle (label b n j z d x) (offset b r) = label b n j z (!d) x := by
  obtain ⟨A,B,hA,hB⟩ := location n j z x h
  rw [hB d,hB (!d),← hA,← Nat.add_zero A.length,toggle_append]
  rfl

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
