module

public import QGCT.Resolution.Visible

/-!
# Finite noisy memory, tensor prices, gate cost and free controls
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

open QGCT.Frobenius

variable (s : Bool) (i d n : ℕ)
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def Exceeds := ¬ FitsAt s i n (2*d+1)

theorem crossing : Exceeds s i d n ↔ Control.Crosses s i d n := by
  rw [Exceeds,fits_iff,not_not,Control.Crosses,Control.calibrated,
    show (2*d+1)/2 = d by omega]

theorem bounded :
    (Exceeds s i d n ↔ ¬ FitsAll s i n (2*d)) ∧
    (Exceeds s i d n ↔ Detects (board s i (2*n+1) d k p)) ∧
    (Exceeds s i d n ↔ Torsion.FreeAt s i (2*n+1) d k p) ∧
    (Exceeds s i d n ↔ Control.Universal (Control.finiteSet s i (2*n+1) d k p)) ∧
    (Exceeds s i d n ↔
      Blocks.size (Blocks.finitePair k p s i (2*n+1)) (2*(d+1)) = 4*(d+1)+1) := by
  rw [crossing]
  obtain ⟨hh,hu,hb⟩ := Control.finite_transfer s i d n k p
  refine ⟨?_,?_,hh,hu,hb⟩
  · rw [← permanent,fits_iff,not_not,show (2*d)/2 = d by omega,
      Control.Crosses,Control.calibrated]
  rw [exact_board,Control.Crosses,Control.calibrated]

def Diverges := ∀ a, ∃ m, Exceeds s i a m

theorem binary :
    ∃ (C : Cycle) (j : ℕ), Decides j C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Diverges false j) ∧
      (Diverges false j ↔ MaximalMemory false j) ∧
      (Diverges false j ↔ Control.every false j) ∧
      (∀ d n, Exceeds false j d n ↔ Detects (board false j (2*n+1) d (ZMod 2) 2)) := by
  obtain ⟨C,j,hj,he,_⟩ := Control.binary_meter
  have hm : Diverges false j ↔ Control.every false j :=
    forall_congr' fun a => exists_congr fun m => crossing _ _ _ _
  have hp := he.trans hm.symm
  exact ⟨C,j,hj,hp,hp.symm.trans
    ((not_congr C.easy_iff.symm).trans (maximal_iff hj false).symm),hm,
    fun d n => (bounded false j d n _ _).2.1⟩

end QGCT.Resolution
