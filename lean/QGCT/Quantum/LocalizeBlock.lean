module

public import QGCT.Quantum.LocalizeSignal

/-!
# Twelve positions per original gate

Slots 0 through 5 compute the three tests in both polarities.
Slots 6 through 8 compute their disjunction and its negation. Slots
9 and 10 force each operand when required. Slot 11 performs the
original operation. Ordinary blocks have unused constant slots.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

open Equiv

def addr (g : Fin s) (i : Fin 12) := finProdFinEquiv (g,i)
def ref (g : Fin s) (i : Fin 12) : Wire n (s*12) := .gate (addr g i)

def lift : Wire n s → Wire n (s*12)
  | .input i => .input i
  | .gate g => ref g 11

lemma lift_prior {u : Wire n s} {g : Fin s} (hu : u.rank ≤ g.val) (i : Fin 12) :
    (lift u).rank ≤ (addr g i).val := by
  cases u with
  | input j => exact Nat.zero_le _
  | gate h =>
    change h.val+1 ≤ g.val at hu
    change 11 + 12*h.val+1 ≤ i.val+12*g.val
    omega

def zeroLine : Line signature n s := ⟨Op.const false,fun a => a.elim0⟩
def negLine (w : Wire n s) : Line signature n s := ⟨Op.not,fun _ => w⟩

def rawTest : Option (Gain C E) → Line signature n s
  | none => zeroLine
  | some p => Surplus.join (!p.b) (.input p.i) (.input p.j)

def positive : Option (Gain C E) → Bool
  | none => true
  | some p => p.b

def chooseWire (g : Fin C.size) (t : Option (Gain C E)) (i j : Fin 12) :
    Wire n (C.size*12) := if positive t then ref g i else ref g j

def desired (op : Op) (c : Bool) := match op with
  | .not => !c
  | _ => c

lemma desired_ok (op : Op) (t : Fin (signature.Arity op) → Bool) :
    interpretation op (fun _ => desired op (interpretation op t)) = interpretation op t := by
  cases op <;> simp [interpretation,desired]

namespace Assignment

variable (M : Assignment A)

def target (g : Fin C.size) := desired (C.program.lines g).op (traceAt C M.z (.gate g))

def mask (g : Fin C.size) (r : Fin 2) : Line signature n (C.size*12) :=
  if M.pulse M.z g then
    Surplus.join (M.target g) (ref g (if M.target g then 7 else 8)) (lift (M.child g r))
  else zeroLine

def index (r : Fin 2) : Fin 12 := if r = 0 then 9 else 10

def synth (g : Fin C.size) : Line signature n (C.size*12) :=
  if M.pulse M.z g then
    ⟨(C.program.lines g).op,fun a => ref g (index (place (C:=C) g a))⟩
  else (C.program.lines g).mapWires lift

def block (g : Fin C.size) : Fin 12 → Line signature n (C.size*12)
  | 0 => rawTest (watch A (.gate g))
  | 1 => negLine (ref g 0)
  | 2 => rawTest (watch A (M.child g 0))
  | 3 => negLine (ref g 2)
  | 4 => rawTest (watch A (M.child g 1))
  | 5 => negLine (ref g 4)
  | 6 => Surplus.join true (chooseWire g (watch A (.gate g)) 0 1)
      (chooseWire g (watch A (M.child g 0)) 2 3)
  | 7 => Surplus.join true (ref g 6) (chooseWire g (watch A (M.child g 1)) 4 5)
  | 8 => negLine (ref g 7)
  | 9 => M.mask g 0
  | 10 => M.mask g 1
  | 11 => M.synth g

def lines (t : Fin (C.size*12)) : Line signature n (C.size*12) :=
  M.block (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

lemma lines_addr (g : Fin C.size) (i : Fin 12) :
    M.lines (addr g i) = M.block g i := by simp [lines,addr]

end Assignment

end QGCT.Quantum.Localize
