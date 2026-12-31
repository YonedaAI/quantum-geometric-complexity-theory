module

public import QGCT.Resolution.Fit

/-!
# Full finite Frobenius detection at the same cutoff
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Torsion (Meets stream)
open QGCT.Frobenius

variable (s : Bool) (i M d : ℕ)

theorem initial_image :
    (range M).image (stream s i) = range (Blocks.highest (stream s i) M) := by
  ext l
  rw [mem_range,← Blocks.meets_iff,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,mem_range.mp hj,le_rfl⟩
  rintro ⟨j,hj,hl⟩
  rcases hl.eq_or_lt with h|h
  · exact ⟨j,mem_range.mpr hj,h.symm⟩
  obtain ⟨a,ha,he⟩ := Control.earlier h
  exact ⟨a,mem_range.mpr (by omega),he⟩

theorem exact_visible : (visible (sample s i) M).card = Blocks.highest (stream s i) M := by
  change ((range M).image (frequency ∘ stream s i)).card = _
  rw [← image_image,card_image_of_injective _ ordered.injective,initial_image,card_range]

theorem exact_board (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Detects (board s i M d k p) ↔ Meets (stream s i) M d := by
  rw [detects_iff (board_sharp _ _ _ _ _ _),Frobenius.width,capacity,exact_visible,
    Blocks.meets_iff]
  omega

theorem memory (n D : ℕ) :
    FitsAt s i n D ↔ 2 * Blocks.highest (stream s i) (2*n+1) ≤ D := by
  rw [fits_iff,Blocks.meets_iff]
  omega

end QGCT.Resolution
