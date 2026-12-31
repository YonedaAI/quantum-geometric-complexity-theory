module

public import QGCT.Transit.State

/-!
# Exact simulation by the projected reader, including timeout and silent halt
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transit

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
variable {Q : Type} {x y z : List ℕ} {p L T t : ℕ} {q : Q}
variable {d : Desc} {c : SCfg} {r : Entry}

variable {u : Forbidden} {o : List ℕ}

theorem step (hd : permitted d u) (ht : legal d u c.workTapes) (x o : List ℕ) :
    let a := stepOut d x (c,o)
    legal d u a.1.workTapes ∧
      (reader d).next x (code d c o) c.inputPos = (code d a.1 a.2,a.1.inputPos) := by
  simp only [stepOut,Universal.step,Reader.next,reader,code]
  cases hq : c.state with
  | none => exact ⟨ht,by simp [pack,update,hq]⟩
  | some q =>
    rw [value]
    change (legal _ _ _) ∧ react d _ _ _ _ (locate d (c.key x q)) = _
    cases h : locate d (c.key x q) with
    | none =>
      unfold locate at h
      simp only [h]
      exact ⟨ht,by simp [pack,react]⟩
    | some r =>
      obtain ⟨hv,he⟩ := transition hd ht (locate_spec h).1
      unfold locate at h
      simp only [h]
      exact ⟨hv,by simp only [react,Act.apply,record_eq,he]⟩

def observed (d : Desc) (x : List ℕ) (t : ℕ) (c : SCfg) (o : List ℕ) :=
  let a := (stepOut d x)^[t] (c,o)
  (a.2,a.1.state.isNone) = ([1],true)

theorem simulation (hd : permitted d u) (ht : legal d u c.workTapes) (x : List ℕ) (t : ℕ)
    (o : List ℕ) :
    (reader d).run x t (code d c o) c.inputPos = true ↔ observed d x t c o := by
  induction t generalizing c o with
  | zero => exact tests d c o
  | succ t ih =>
    by_cases ha : (reader d).test (code d c o) = true
    · have hh := (tests ..).mp ha
      have hn : c.state = none :=
        Option.isNone_iff_eq_none.mp (congrArg Prod.snd hh)
      rw [Reader.stop _ ha,observed]
      simp only [Function.iterate_fixed (stepOut_of_state_eq_none hn o) (t+1),hh]
    obtain ⟨h,he⟩ := step hd ht x o
    rw [Reader.run]
    simp only [Bool.eq_false_iff.mpr ha,Bool.false_or,he,ih h,observed,
      Function.iterate_succ_apply]

def start (d : Desc) := code d (init d) []

theorem simulate_exact (hd : limited d) (x : List ℕ) (t : ℕ) :
    (reader d).run x t (start d) 1 = true ↔ Accepts d x t := by
  obtain ⟨_,h⟩ := permitted_choice hd
  exact simulation h (initial _ _) x t []
end QGCT.Transit
