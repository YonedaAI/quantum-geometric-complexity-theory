module

public import QGCT.Interferometer.Threshold

/-!
# Loss of one dimension, two Frobenius classes and the next physical sample
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Frobenius

namespace QGCT.Interferometer

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {i : ℕ} {A : Set Word}

/-- Two measurements on the same physical space, using the same fixed unit probe,
agree on all words up to and including N but differ at exactly the next length. -/
def Ambiguous (s : Bool) (i N : ℕ) :=
  ∃ B : Experiment Hilbert, Fits (record s i) N B input ∧
    ∃ w : List Bool, w.length = N+1 ∧ table B input () () w ≠ record s i () () w

theorem ambiguous_iff (hi : Decides i A) (s : Bool) (N : ℕ) :
    Ambiguous s i N ↔ N/2 ∈ band s i := by
  have hn : (¬ForcesThrough (device (phases s i)) input N (N+1)) ↔ N/2 ∈ band s i := by
    rw [(selection _).decides_next,known hi,not_not]
  rw [← hn]
  constructor
  · rintro ⟨B,hB,w,hw,he⟩ h
    exact he (h B hB () () w hw.le)
  intro h
  unfold ForcesThrough at h
  push Not at h
  obtain ⟨B,hB,hh⟩ := h
  refine ⟨B,hB,?_⟩
  by_contra! he
  apply hh
  intro a b w hw
  rcases Nat.eq_or_lt_of_le hw with hw|hw
  · exact he w hw
  exact hB a b w (by omega)

theorem local_transfer (hi : Decides i A) (s : Bool) (N : ℕ) :
    (Ambiguous s i N ↔ ¬Possible (record s i) N N) ∧
    (Ambiguous s i N ↔ Detects (paired s i (N/2) k p)) ∧
    (Ambiguous s i N ↔ ∃ M, Detects (board s i M (N/2) k p)) ∧
    (Ambiguous s i N ↔ 0 < (observed s i (N/2)).det) := by
  rw [ambiguous_iff hi,window hi,lt_self_iff_false,false_or,not_not,observed_eq]
  exact ⟨Iff.rfl,joint_band k p hi s _,witnessed k p hi,hi.test s _⟩

def MaximalMemory (s : Bool) (i : ℕ) :=
  ∀ N d, Possible (record s i) N d ↔ N < d

theorem maximal_iff (hi : Decides i A) (s : Bool) : MaximalMemory s i ↔ ¬Easy s A := by
  constructor
  · intro h
    apply hi.unbounded_iff.mpr
    intro d
    have hm := h (2*d) (2*d)
    rw [window hi,lt_self_iff_false,false_or,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hm
    exact of_not_not hm.mp
  intro hn N d
  rw [window hi]
  exact or_iff_left (not_not.mpr (hi.full hn _))

theorem equiv_next (hi : Decides i A) (s : Bool) :
    MaximalMemory s i ↔ ∀ N, Ambiguous s i N := by
  rw [maximal_iff hi]
  constructor
  · intro h N
    exact (ambiguous_iff hi s N).mpr (hi.full h _)
  intro h
  apply hi.unbounded_iff.mpr
  intro d
  simpa using (ambiguous_iff hi s _).mp (h (2*d))

theorem binary :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ MaximalMemory false i) ∧
      (MaximalMemory false i ↔ ∀ N, Ambiguous false i N) ∧
      (MaximalMemory false i ↔ Rotor.Complete false i) ∧
      (MaximalMemory false i ↔ JointLevels (ZMod 2) 2 false i) ∧
      (∀ N, Ambiguous false i N ↔ Detects (paired false i (N/2) (ZMod 2) 2)) := by
  obtain ⟨C,i,hi,_⟩ := Frobenius.binary
  have he := maximal_iff hi false
  exact ⟨C,i,hi,(not_congr C.easy_iff.symm).trans he.symm,equiv_next hi false,
    he.trans (Rotor.equivalent false hi).symm,he.trans (joint_criterion _ _ hi false),
    fun N => (local_transfer (ZMod 2) 2 hi false N).2.1⟩

end QGCT.Interferometer
