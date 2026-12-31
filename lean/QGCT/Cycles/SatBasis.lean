module

public import QGCT.Cycles.SatHalfArithmetic

/-!
# A fixed interpolation basis and the additional tests certifying support

An indicator vector marks its true positions. The first bit controls
projection or intersection. For support certificates the first true bit
of a suffix may be added freely.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Frame

open Condition

def step (c : Condition) (b : Bool) : Condition := if b then common c else project c

def selects (c : Condition) : List Bool → Bool
  | [] => allowed c Context.any
  | b :: w => selects (step c b) w

def spare : List Bool → Bool
  | [] => true
  | true :: w => selects possible w
  | false :: w => spare w

def menu : List Bool → Bool
  | [] | [_] => true
  | true :: b :: w => !(b :: w).contains true
  | false :: true :: w => selects between w
  | false :: false :: w => spare w

def mask (x : BitString n) : Finset (Fin n) := univ.filter fun i => x i = true

def usable (c : Condition) (x : BitString n) := selects c (List.ofFn x) = true

def tests (n : ℕ) : Finset (BitString n) := univ.filter fun x => menu (List.ofFn x) = true

theorem word_cons (b : Bool) (x : BitString n) :
    List.ofFn (cons b x) = b :: List.ofFn x := by
  rw [List.ofFn_succ,cons_zero]
  exact congrArg (fun y => b :: List.ofFn y) (tail_cons b x)

theorem mask_cons_false (x : BitString n) : mask (cons false x) = shifted (mask x) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mask,shifted]
  | succ j =>
    rw [mask,mem_filter]
    simp [mask,shifted,cons]

theorem mask_cons_true (x : BitString n) : mask (cons true x) = insert 0 (shifted (mask x)) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mask]
  | succ j =>
    rw [mask,mem_filter]
    simp [mask,shifted,cons]

theorem projects_nonempty : ∀ c, c ≠ empty → project c ≠ empty := by decide

theorem rejects_empty (w : List Bool) : selects empty w = false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [selects,show step empty b = empty by cases b <;> rfl,ih]

def inside (c d : Condition) : Prop := ∀ z, allowed c z = true → allowed d z = true

theorem inside_step : ∀ c d b b', inside c d → (b' = true → b = true) →
    inside (step c b) (step d b') := by
  unfold inside
  decide

theorem inside_possible : ∀ c, inside c possible := by
  unfold inside
  decide

theorem selects_mono {c d : Condition} (h : inside c d) (w : List Bool)
    (hw : selects c w = true) : selects d w = true := by
  induction w generalizing c d with
  | nil => exact h _ hw
  | cons b w ih => exact ih (inside_step _ _ _ _ h (fun he => he)) hw

theorem selects_spare (c : Condition) (w : List Bool) (h : selects c w = true) :
    spare w = true := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih =>
    rw [selects] at h
    cases b
    · exact ih _ h
    exact selects_mono (inside_possible _) _ h

theorem basis_tests (x : BitString n) (h : usable initial x) : x ∈ tests n := by
  suffices ∀ w, selects initial w = true → menu w = true from
    mem_filter.mpr ⟨mem_univ _,this _ h⟩
  rintro (_|⟨b,_|⟨e,w⟩⟩) hw
  · rfl
  · rfl
  cases b
  · cases e
    · exact selects_spare between w hw
    exact hw
  exact False.elim (Bool.false_ne_true ((rejects_empty (e :: w)).symm.trans hw))

theorem usable_step (c : Condition) (b : Bool) (x : BitString n) :
    usable c (cons b x) ↔ usable (step c b) x := by
  rw [usable,word_cons,selects]
  rfl

end Frame

end PrefixGeometry

end QGCT.Cycles
