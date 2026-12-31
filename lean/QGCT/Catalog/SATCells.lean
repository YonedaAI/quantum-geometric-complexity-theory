module

public import QGCT.Catalog.SATCut
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words

/-!
# Splicing inside the binary variable names

Each raw data bit occupies eight positions after three layers of
framing. Equal suffixes of the first name and equal prefixes of
the second ensure a legal splice at every cut between these marks.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

variable {r t u k : ℕ}

def digits (i : Name d) : List Bool := BitString.lowBits d i.val

@[simp] theorem digits_length (i : Name d) : (digits i).length = d :=
  BitString.length_lowBits _ _

theorem encoded (i : Name d) : encNat (number i) = digits i ++ [true] := by
  rw [Encoding.encNat_apply,number,Nat.add_comm,bits_add_two_pow i.isLt]
  rfl

def cells (x : List Bool) : List Bool :=
  x.flatMap fun v => [true,true,true,true,true,true,true,v]

@[simp] theorem cells_append (x y : List Bool) :
    cells (x ++ y) = cells x ++ cells y := List.flatMap_append ..

@[simp] theorem cells_length (x : List Bool) : (cells x).length = 8*x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change ([true,true,true,true,true,true,true,a] ++ cells x).length = _
    simp [ih]
    omega

def ending (v : Bool) : List Bool :=
  delimit (delimit (delimit [true] ++ [v]))

theorem framed (x : List Bool) (v : Bool) :
    delimit (delimit (delimit (x ++ [true]) ++ [v])) = cells x ++ ending v := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append,delimit_cons,cells,List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

theorem shape (i : Name d) (v : Bool) :
    encCNF (atom (number i) v) = cells (digits i) ++ ending v := by
  simp only [encCNF,atom,Encoding.encList_singleton,Encoding.encProd_apply,encoded]
  exact framed _ _

@[simp] theorem ending_length (v : Bool) : (ending v).length = 19 := rfl

theorem pieces (p : ℕ) (i j : Name d) :
    sample p i j = (cells (digits i) ++ ending true) ++ middle p ++
      (cells (digits j) ++ ending false) := by
  rw [sample,head,tail,shape,shape]

theorem same_drop {i j : Name d} (h : (digits i).drop t = (digits j).drop t)
    (hk : 8*t ≤ k) (z : Name d) :
    (sample p i z).drop k = (sample p j z).drop k := by
  rw [pieces,pieces,← List.take_append_drop t (digits i),← List.take_append_drop t (digits j)]
  simp only [cells_append,List.append_assoc,h]
  have hd (v : Name d) : (cells ((digits v).take t)).drop k = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  simp [List.drop_append,hd]

theorem same_take {i j : Name d} (h : (digits i).take u = (digits j).take u)
    (hu : u ≤ d) (hk : k ≤ 8*d+19+11*p+8*u) (z : Name d) :
    (sample p z i).take k = (sample p z j).take k := by
  rw [pieces,pieces,← List.take_append_drop u (digits i),← List.take_append_drop u (digits j)]
  simp only [cells_append,← List.append_assoc,h]
  have ht : k ≤ (cells (digits z) ++ ending true ++ middle p ++ cells ((digits j).take u)).length := by
    simp [min_eq_left hu]
    omega
  simp only [List.append_assoc _ _ (ending false),List.take_append_of_le_length ht]

theorem splice {i j : Name d} (ht : (digits i).drop t = (digits j).drop t)
    (hu : (digits i).take u = (digits j).take u) (hd : u ≤ d)
    (hk : 8*t ≤ k) (hk' : k ≤ 8*d+19+11*p+8*u) :
    (sample p i i).take k ++ (sample p j j).drop k = sample p i j := by
  rw [same_take hu hd hk' i,same_drop ht.symm hk j,List.take_append_drop]

end QGCT.Catalog.Split
