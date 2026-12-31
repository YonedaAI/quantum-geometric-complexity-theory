module

public import QGCT.Frobenius.Marked
public import QGCT.Frobenius.Cycle

/-!
# Structural transfer through two fixed Frobenius classes

A marked readout has no cutoff. The vector defining its rank-one
projector depends on the whole correlation sequence. This theorem does
not assert polynomial-time preparation of that projector.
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
variable {i : ℕ} {A : Set Word}

theorem joint_band (hi : Decides i A) (s : Bool) (d : ℕ) :
    d ∈ band s i ↔ Detects (paired s i d k p) := by
  rw [full_iff,paired_det,Complex.ofReal_ne_zero,observed_eq]
  constructor
  · exact fun h => (hi.open_level h).1.ne'
  intro h
  by_contra hh
  exact h (hi.closed_level hh (data _ _))

theorem unified (D : Description) (hi : Decides i D.language) (s : Bool) (d : ℕ) :
    (frequency d ∈ Shift.lowBand D s ↔ Detects (paired s i d k p)) ∧
    (Detects (paired s i d k p) ↔ 0 < (observed s i d).det) ∧
    (Detects (paired s i d k p) ↔ ∃ M, Detects (board s i M d k p)) ∧
    (Detects (paired s i d k p) ↔ ∀ᶠ M in atTop, Detects (board s i M d k p)) := by
  have hj := joint_band k p hi s d
  refine ⟨?_,?_,hj.symm.trans (witnessed k p hi),hj.symm.trans (stable k p hi)⟩
  · rw [Shift.identification D s hi,in_grid,hj]
  · rw [← hj,observed_eq]
    exact hi.test s d

def JointLevels (s : Bool) (i : ℕ) := ∀ d, Detects (paired s i d k p)

theorem joint_criterion (hi : Decides i A) (s : Bool) :
    ¬Easy s A ↔ JointLevels k p s i :=
  hi.unbounded_iff.trans (forall_congr' fun d => joint_band k p hi s d)

theorem joint_cycle (C : Cycle) (hi : Decides i C.verifier.language) :
    (P encBits ≠ NP encBits ↔ JointLevels k p false i) ∧
    (JointLevels k p false i ↔ AllLevels k p false i) ∧
    (JointLevels k p false i ↔ Rates.Free (correlation false i)) := by
  have he := joint_criterion k p hi false
  exact ⟨(not_congr C.easy_iff.symm).trans he,
    he.symm.trans (criterion k p hi false),he.symm.trans (hi.affine false)⟩

theorem joint_binary :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ JointLevels (ZMod 2) 2 false i) ∧
      (JointLevels (ZMod 2) 2 false i ↔ AllLevels (ZMod 2) 2 false i) ∧
      (JointLevels (ZMod 2) 2 false i ↔ Rates.Free (correlation false i)) := by
  obtain ⟨C,i,hi,_⟩ := binary
  exact ⟨C,i,hi,joint_cycle _ _ C hi⟩

end QGCT.Frobenius
