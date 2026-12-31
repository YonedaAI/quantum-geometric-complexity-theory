module

public import QGCT.Control.Closure
public import QGCT.Torsion.Cycle

/-!
# The binary language criterion as single-qubit controllability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion

namespace QGCT.Control

open QGCT.Langlands.Arithmetic QGCT.Frobenius

variable (s : Bool) (i M d : ℕ)
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def limitSet := reach (clock k p (frob k p 6)).val (label k p s i d (frob k p 6)).val

def finiteSet := reach (clock k p (frob k p 6)).val (parameterAt s i M d k p (frob k p 6)).val

theorem limit_eq : limitSet s i d k p = reach tick (reflect (reading s i d)) := by
  rw [limitSet,Torsion.clock,label,parameter_frob,parameter_frob]
  rfl

theorem finite_eq :
    finiteSet s i M d k p = reach tick (reflect (amplitude (stream s i) M d)) := by
  rw [finiteSet,Torsion.clock,parameter_frob,frob_at]
  rfl

theorem finite_control : Universal (finiteSet s i M d k p) ↔ FreeAt s i M d k p := by
  rw [finite_eq,exact_control (inside _ _ _),Rat.cast_ne_zero,free_at,nonzero]

variable {i} {A : Set Word}

theorem detect (hi : Decides i A) :
    Universal (limitSet s i d k p) ↔ d ∈ band s i := by
  rw [limit_eq,exact_control (small_reading _ _ _),Ne,absent s hi,not_not]

theorem read_target (hi : Decides i A) :
    (probe ∈ limitSet s i d k p ↔ Infinite (joint k p s i d)) ∧
    (probe ∈ limitSet s i d k p ↔ ∃ N, probe ∈ finiteSet s i N d k p) ∧
    (probe ∈ limitSet s i d k p ↔ ∀ᶠ N in atTop, Universal (finiteSet s i N d k p)) := by
  have ha : probe ∈ limitSet s i d k p ↔ d ∈ band s i := by
    rw [← detect s d k p hi,limit_eq,one_target (small_reading _ _ _)]
  have hb (N) : probe ∈ finiteSet s i N d k p ↔ FreeAt s i N d k p := by
    rw [← finite_control,finite_eq,one_target (inside _ _ _)]
  exact ⟨ha.trans (band_iff k p hi s),ha.trans ((witness s k p hi).symm.trans
    (exists_congr fun N => (hb N).symm)),ha.trans ((stable_free s k p hi).symm.trans
    (eventually_congr (Eventually.of_forall fun N => (finite_control s i N d k p).symm)))⟩

def allTargets (s : Bool) (i : ℕ) := ∀ d, probe ∈ limitSet s i d k p

def allControls (s : Bool) (i : ℕ) := ∀ d, Universal (limitSet s i d k p)

theorem binary_control :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ allTargets (ZMod 2) 2 false i) ∧
      (allTargets (ZMod 2) 2 false i ↔ allControls (ZMod 2) 2 false i) ∧
      (allControls (ZMod 2) 2 false i ↔ activated (ZMod 2) 2 false i) := by
  obtain ⟨C,i,hi,hc,_,_⟩ := binary_prefix
  have hu : allControls (ZMod 2) 2 false i ↔ activated (ZMod 2) 2 false i :=
    forall_congr' fun d =>
      (detect false d (ZMod 2) 2 hi).trans (witness (d := d) false (ZMod 2) 2 hi).symm
  have ht : allTargets (ZMod 2) 2 false i ↔ allControls (ZMod 2) 2 false i := by
    apply forall_congr'
    intro d
    rw [limit_eq,one_target (small_reading _ _ _)]
  exact ⟨C,i,hi,hc.trans (ht.trans hu).symm,ht,hu⟩

end QGCT.Control
