module

public import QGCT.Deletion.Calibration
public import QGCT.Deletion.Executable

/-!
# An executable test calibrated for uniform sampling
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

def hasEmpty (x : Word) : Bool := decide (([] : Clause ℕ) ∈ formula x)

theorem hasEmpty_iff (x : Word) : hasEmpty x = true ↔ EmptyClause x := by
  simp only [hasEmpty,decide_eq_true_eq,EmptyClause]

def alarm (x y z : Word) (a b c : Bool) : Bool :=
  if hasEmpty x then decide (y = x ∧ z = x) && a else conflict x y z a b c

theorem refutes_alarm {x y z : Word} {a b c : Bool} (h : alarm x y z a b c = true)
    {F : Set Word} (hx : x ∈ F ↔ a = true) (hy : y ∈ F ↔ b = true)
    (hz : z ∈ F ↔ c = true) :
    ¬ Right F x ∨ ¬ Right F y ∨ ¬ Right F z := by
  unfold alarm at h
  split at h
  · rename_i he
    have hs := (hasEmpty_iff x).mp he
    exact Or.inl (fun hr => hs.no (hr.mp (hx.mpr (Bool.and_eq_true_iff.mp h).2)))
  exact refutes h hx hy hz

theorem alarm_iff (f : Word → Bool) (x : Word) :
    (∃ y z, alarm x y z (f x) (f y) (f z) = true) ↔ Guarded {w | f w = true} x := by
  by_cases he : EmptyClause x
  · simp [alarm,(hasEmpty_iff x).mpr he,Guarded,he]
  have hn : hasEmpty x = false := Bool.eq_false_iff.mpr (mt (hasEmpty_iff x).mp he)
  simp only [alarm,hn,Bool.false_eq_true,ite_false,conflict_iff,Guarded,ite_eq_right he,detected]
end QGCT.Deletion
