module

public import QGCT.Alignment.Transfer
public import QGCT.Separation.Verifier
public import Mathlib.Order.PiLex

/-!
# One extra bit suffices for every verifier
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

abbrev Label (m : ℕ) := Lex (BitString (m+1))
variable {m : ℕ}

def root (m : ℕ) : Label m := toLex (fun _ => false)

def includeBit (z : BitString m) : Label m := toLex (Fin.cons true z)

def guard (f : BitString m → Bool) (x : Label m) : Bool :=
  (ofLex x) 0 && f (Fin.tail (ofLex x))

@[simp] theorem guard_empty (f : BitString m → Bool) : guard f (root m) = false := by
  simp [guard, root]

@[simp] theorem guard_yes (f : BitString m → Bool) (z : BitString m) :
    guard f (includeBit z) = f z := by simp [guard,includeBit]

theorem label_card (m : ℕ) : Fintype.card (Label m) = 2^(m+1) := by
  simp [Label, BitString]

theorem include_tail (z : BitString m) : Fin.tail (ofLex (includeBit z)) = z := by
  simp [includeBit]

theorem label_count (f : BitString m → Bool) : Phase.count (guard f) = Phase.count f := by
  symm
  apply card_bij (fun z _ => includeBit z)
  · simp [Quantum.accepting]
  · intro x _ y _ h
    simpa only [include_tail] using congrArg (fun z => Fin.tail (ofLex z)) h
  · intro y hy
    have h := (mem_filter.mp hy).2
    unfold guard at h
    obtain ⟨he,hf⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨Fin.tail (ofLex y),mem_filter.mpr ⟨mem_univ _,hf⟩,?_⟩
    apply ofLex.injective
    simp only [includeBit, ofLex_toLex]
    funext i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using he.symm
    | succ j => simp [Fin.tail_def]

def route (f : BitString m → Bool) : Equiv.Perm (Label m) := shuffle (guard_empty f)

theorem route_decision (f : BitString m → Bool) :
    route f (root m) ≠ root m ↔ ∃ z, f z = true := by
  rw [route, decision, ← Phase.count_pos, ← Phase.count_pos, label_count]

local instance (priority := high) labelDecEq : DecidableEq (Label m) :=
  (inferInstance : LinearOrder (Label m)).toDecidableEq

theorem route_rank (K : Type*) [Field K] (f : BitString m → Bool) :
    (1 - GeometricComplexity.basisMap K (route f)).rank = Phase.count f :=
  (defect K (guard_empty f)).trans (label_count f)
end QGCT.Alignment
