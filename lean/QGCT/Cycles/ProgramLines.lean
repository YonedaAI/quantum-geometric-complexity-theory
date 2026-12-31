module

public import QGCT.Cycles.VetoSize
public import QGCT.Moments.Circuits

/-!
# Truth-table rules of a shared De Morgan program

Use both Boolean values of each input and gate wire. Each program line
contributes four implications, possibly with repetitions for unary and
nullary gates. Widening the line to the final wire type preserves the
strict dependency order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

abbrev ProgramOf (n g : ℕ) := Program signature n g
abbrev LineOf (n g : ℕ) := Line signature n g
abbrev Signal (n g : ℕ) := Wire n g × Bool
abbrev Pattern := Fin 2 → Bool
abbrev Rule (g : ℕ) := Fin g × Pattern

def level : Wire n g → ℕ
  | .input _ => 0
  | .gate i => i.val+1

@[simp] theorem level_cast (w : Wire n g) :
    level (Wire.Renaming.castSucc w)=level w := by cases w <;> rfl

theorem line_earlier (p : ProgramOf n g) (i : Fin g) :
    ∀ j, level ((p.lines i).wires j) < i.val+1 := by
  induction p with
  | empty => exact Fin.elim0 i
  | @gate g p l ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Program.lines_gate_last]
      intro j
      change level (Wire.Renaming.castSucc (l.wires j)) < g+1
      rw [level_cast]
      cases l.wires j with
      | input => exact Nat.zero_lt_succ _
      | gate t => exact Nat.succ_lt_succ t.isLt
    rw [Program.lines_gate_castSucc]
    intro j
    change level (Wire.Renaming.castSucc ((p.lines k).wires j)) < k.val+1
    rw [level_cast]
    exact ih k j

theorem arity_le (l : LineOf n g) : signature.Arity l.op≤2 := by
  cases l.op <;> simp

def arg (l : LineOf n g) (z : Pattern) (j : Fin (signature.Arity l.op)) :=
  z (Fin.castLE (arity_le l) j)

def observe (l : LineOf n g) (v : Wire n g → Bool) : Pattern :=
  fun j => if hj : j.val < signature.Arity l.op then v (l.wires ⟨j.val,hj⟩) else false

theorem arg_observe (l : LineOf n g) (v : Wire n g → Bool) (j : Fin (signature.Arity l.op)) :
    arg l (observe l v) j=v (l.wires j) := by
  simp [arg,observe]

def uses (l : LineOf n g) (z : Pattern) : Set (Signal n g) :=
  Set.range fun j => (l.wires j,arg l z j)

def result (p : ProgramOf n g) (r : Rule g) : Signal n g :=
  (.gate r.1, interpretation (p.lines r.1).op (arg (p.lines r.1) r.2))

theorem result_fresh (p : ProgramOf n g) (r : Rule g) :
    result p r ∉ uses (p.lines r.1) r.2 := by
  rintro ⟨j,h⟩
  have he := congrArg (fun w : Signal n g => level w.1) h
  exact (line_earlier p r.1 j).ne he

theorem pattern_eval (p : ProgramOf n g) (r : Rule g) (x : BitString n)
    (h : ∀ j, arg (p.lines r.1) r.2 j=
      p.trace interpretation x ((p.lines r.1).wires j)) :
    (result p r).2=p.trace interpretation x (result p r).1 := by
  change interpretation (p.lines r.1).op (arg (p.lines r.1) r.2)=p.eval interpretation x r.1
  rw [funext h,← p.lines_eval interpretation x r.1]
  rfl

theorem uses_bound (l : LineOf n g) (z : Pattern) :
    Fintype.card (uses l z) ≤ 2 := by
  let f : Fin (signature.Arity l.op) → uses l z :=
    fun j => ⟨(l.wires j,arg l z j),j,rfl⟩
  have h := Fintype.card_le_of_surjective f (by rintro ⟨_,j,rfl⟩; exact ⟨j,rfl⟩)
  rw [Fintype.card_fin] at h
  exact h.trans (arity_le _)

end Quantified

end Switching

end QGCT.Cycles
