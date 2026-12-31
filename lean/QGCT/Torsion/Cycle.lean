module

public import QGCT.Torsion.Prefix

/-!
# Finitary witnesses on the binary field

The level quantifier is unbounded. For a fixed level the activating
prefix, when it exists, is finite.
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

namespace QGCT.Torsion

open QGCT.Frobenius

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def activated (s : Bool) (i : ℕ) := ∀ d, ∃ N, FreeAt s i N d k p

def persistent (s : Bool) (i : ℕ) := ∀ d, ∀ᶠ N in atTop, FreeAt s i N d k p

variable {i : ℕ} {A : Set Word}

theorem activated_iff (hi : Decides i A) (s : Bool) :
    activated k p s i ↔ ¬Easy s A :=
  (forall_congr' fun _ => witness s k p hi).trans hi.unbounded_iff.symm

theorem persistent_iff (hi : Decides i A) (s : Bool) :
    persistent k p s i ↔ activated k p s i :=
  forall_congr' fun _ => (stable_free s k p hi).trans (witness s k p hi).symm

theorem binary_prefix :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ activated (ZMod 2) 2 false i) ∧
      (activated (ZMod 2) 2 false i ↔ persistent (ZMod 2) 2 false i) ∧
      (activated (ZMod 2) 2 false i ↔ allInfinite (ZMod 2) 2 false i) := by
  obtain ⟨C,i,hi,_⟩ := binary
  have h := activated_iff (ZMod 2) 2 hi false
  exact ⟨C,i,hi,(not_congr C.easy_iff.symm).trans h.symm,(persistent_iff _ _ hi _).symm,
    h.trans (hard _ _ hi _)⟩

end QGCT.Torsion
