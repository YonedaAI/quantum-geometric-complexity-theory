module

public import QGCT.Ensemble.Endpoints
public import QGCT.Control.Meter

/-!
# One pulse program for all tested levels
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

open QGCT.Control

namespace QGCT.Ensemble

open QGCT.Frobenius

variable (s : Bool) (i d M n : ℕ)

def throughLevel (t : ℕ → ℝ) (d : ℕ) := Independent (fun j : Fin (d+1) => t j)

theorem rational (z : ℕ → ℕ) :
    throughLevel (Blocks.approx z M) d ↔ Meets z M d := by
  rw [throughLevel,independent (t := fun j : Fin (d+1) => Blocks.approx z M j)
    (fun j => inside z M j) (fun j => (Torsion.interval z M j).1)]
  have he (j : ℕ) : 0 < Blocks.approx z M j ↔ j < Blocks.highest z M := by
    rw [← Blocks.meets_iff,Blocks.approx,lt_iff_le_and_ne]
    rw [and_iff_right (Torsion.interval z M j).1,ne_comm,Rat.cast_ne_zero,Torsion.nonzero]
    rfl
  rw [Blocks.meets_iff]
  constructor
  · intro h
    exact (he d).mp (h.1 ⟨d,by omega⟩)
  intro h
  refine ⟨fun j => (he j).mpr (by omega),?_⟩
  intro a b hab
  have hh := Blocks.approximation_unique z M
    (a₁ := ⟨a,by omega⟩) (a₂ := ⟨b,by omega⟩) hab
  exact Fin.ext (congrArg (fun j : Fin (Blocks.highest z M+1) => j.val) hh)

theorem calibrated_ensemble :
    Crosses s i d n ↔ throughLevel (Blocks.approx (stream s i) (2*n+1)) d := by
  rw [rational,Crosses,calibrated]

variable {i} {A : Set Word}

theorem through (hi : Decides i A) : throughLevel (reading s i) d ↔ d ∈ band s i := by
  rw [throughLevel,independent (fun _ => small_reading _ _ _) (fun _ => (read_interval _ _ _).1)]
  exact ⟨fun h => (present s hi).mp (h.1 ⟨d,by omega⟩),
    fun h => ⟨fun j => (present s hi).mpr (hi.initial h (by omega)),
      Blocks.distinct s (fun _ hj => hi.initial h (by omega))⟩⟩

theorem full (hi : Decides i A) : Independent (reading s i) ↔ ¬ Easy s A := by
  rw [independent (small_reading s i) (fun j => (read_interval s i j).1),hi.unbounded_iff]
  constructor
  · exact fun h j => (present s hi).mp (h.1 j)
  intro h
  exact ⟨fun j => (present s hi).mpr (h j),
    StrictAnti.injective (fun a b hab => ((Blocks.fall s i) (show a+1 ≤ b from hab)).trans_lt
      (Blocks.drop s (h a)))⟩

theorem binary_joint :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Independent (reading false i)) ∧
      (Independent (reading false i) ↔ every false i) ∧
      (Independent (reading false i) ↔ Blocks.Maximal (ZMod 2) 2 false i) ∧
      (Independent (reading false i) ↔ Rotor.Saturated false i) := by
  obtain ⟨C,i,hi,hc,_,hm,hr⟩ := binary_meter
  have he := (full false hi).trans
    ((Blocks.equivalent (ZMod 2) 2 false hi).symm.trans hm.symm)
  exact ⟨C,i,hi,hc.trans he.symm,he,he.trans hm,he.trans hr⟩

end QGCT.Ensemble
