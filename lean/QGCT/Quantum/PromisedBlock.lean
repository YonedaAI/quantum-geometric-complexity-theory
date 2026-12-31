module

public import QGCT.Quantum.PromisedRule

/-!
# A guarded replacement for each original line

The six raw tests are combined by five AND gates. On their common
subcube the original operation receives only zeros, and a chosen
constant or earlier wire supplies the value instead. Reserved sites
use the original operation on the translated operands.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

def loc (g : Fin s) (r : Fin 18) := finProdFinEquiv (g,r)
def ref (g : Fin s) (r : Fin 18) : Wire n (s*18) := .gate (loc g r)

def transfer : Wire n s → Wire n (s*18)
  | .input i => .input i
  | .gate g => ref g 17

lemma prior {g : Fin s} {w : Wire n s} (h : w.rank ≤ g.val) (r : Fin 18) :
    (transfer w).rank ≤ (loc g r).val := by
  cases w with
  | input _ => exact Nat.zero_le _
  | gate p =>
    change p.val+1 ≤ g.val at h
    change 17+18*p.val+1 ≤ r.val+18*g.val
    omega

def constLine (b : Bool) : Line signature n s := ⟨Op.const b,fun i => i.elim0⟩

def checkLine (z : BitString n) : Option (Fin n) → Line signature n s
  | none => constLine true
  | some i =>
    if z i then join false (.input i) (.input i)
    else Localize.negLine (.input i)

namespace Plan

variable (D : Plan C H z T)

def source (g : Fin C.size) (j : Fin 2) : Wire n C.size :=
  if h : j.val < signature.Arity (C.program.lines g).op then
    (C.program.lines g).wires ⟨j.val,h⟩ else .input D.dummy

def place (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op)) : Fin 2 :=
  ⟨a.val,lt_of_lt_of_le a.isLt (Unbranched.arity_le_two _)⟩

lemma source_place (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op)) :
    D.source g (place (C:=C) g a) = (C.program.lines g).wires a := dite_eq_left a.isLt

lemma source_prior (g : Fin C.size) (j : Fin 2) : (D.source g j).rank ≤ g.val := by
  rw [source]
  split
  · exact Surplus.legal C g _
  exact Nat.zero_le _

def operand (j : Fin 2) : Fin 18 :=
  if j = 0 then 12 else 13

def masked (g : Fin C.size) : Line signature n (C.size*18) :=
  ⟨(C.program.lines g).op,fun a => ref g (operand (place (C:=C) g a))⟩

def candidate (g : Fin C.size) : Line signature n (C.size*18) :=
  match D.target g with
  | .inl true => join false (ref g 10) (ref g 10)
  | .inl false => constLine false
  | .inr w => join false (ref g 10) (transfer w)

def last (H : Finset (Fin C.size)) (g : Fin C.size) : Line signature n (C.size*18) :=
  if g ∈ H then (C.program.lines g).mapWires transfer
  else join true (ref g 15) (ref g 16)

def block (g : Fin C.size) : Fin 18 → Line signature n (C.size*18)
  | 0 => checkLine z (D.pick g 0)
  | 1 => checkLine z (D.pick g 1)
  | 2 => checkLine z (D.pick g 2)
  | 3 => checkLine z (D.pick g 3)
  | 4 => checkLine z (D.pick g 4)
  | 5 => checkLine z (D.pick g 5)
  | 6 => join false (ref g 0) (ref g 1)
  | 7 => join false (ref g 2) (ref g 3)
  | 8 => join false (ref g 4) (ref g 5)
  | 9 => join false (ref g 6) (ref g 7)
  | 10 => join false (ref g 9) (ref g 8)
  | 11 => Localize.negLine (ref g 10)
  | 12 => join false (ref g 11) (transfer (D.source g 0))
  | 13 => join false (ref g 11) (transfer (D.source g 1))
  | 14 => masked g
  | 15 => join false (ref g 11) (ref g 14)
  | 16 => D.candidate g
  | _ => last H g

def lines (t : Fin (C.size*18)) : Line signature n (C.size*18) :=
  D.block (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

lemma lines_loc (g : Fin C.size) (i : Fin 18) :
    D.lines (loc g i) = D.block g i := by simp [loc,lines]

end Plan

end QGCT.Quantum.Promised
