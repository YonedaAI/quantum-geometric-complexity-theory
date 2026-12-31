module

public import QGCT.Frobenius.Transfer

/-!
# The cycle problem in one finite field

The equivalences hold for arbitrary finite base fields. The existence
statement fixes the field of two elements and requires no given verifier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open QGCT.Uniform

namespace QGCT.Frobenius


variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def AllLevels (s : Bool) (i : ℕ) :=
  ∀ d, ∃ M, Detects (board s i M d k p)

theorem criterion {i : ℕ} {A : Set Word} (hi : Decides i A) (s : Bool) :
    ¬Easy s A ↔ AllLevels k p s i :=
  hi.unbounded_iff.trans (forall_congr' fun _ => witnessed k p hi)

theorem cycle (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (P encBits ≠ NP encBits ↔ AllLevels k p false i) ∧
    (AllLevels k p false i ↔ Rates.Free (correlation false i)) ∧
    (AllLevels k p false i ↔ ∀ d, ∀ᶠ M in atTop, Detects (board false i M d k p)) := by
  have he := criterion k p hi false
  exact ⟨(not_congr C.easy_iff.symm).trans he,he.symm.trans (hi.affine false),
    he.symm.trans (hi.unbounded_iff.trans (forall_congr' fun _ => stable k p hi))⟩

theorem binary :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ AllLevels (ZMod 2) 2 false i) ∧
      (AllLevels (ZMod 2) 2 false i ↔ Rates.Free (correlation false i)) := by
  obtain ⟨C⟩ := exists_cycle
  obtain ⟨i,hi⟩ := indexed (isDecidable_of_mem_EXP (NP_subset_EXP C.verifier.in_NP))
  have h := cycle (ZMod 2) 2 C hi
  exact ⟨C,i,hi,h.1,h.2.1⟩

end QGCT.Frobenius
