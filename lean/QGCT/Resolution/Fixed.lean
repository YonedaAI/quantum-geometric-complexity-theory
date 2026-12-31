module

public import QGCT.Resolution.Eliminate

/-!
# At fixed dimension the measurement horizon is independent of precision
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

def breadth (d : ℕ) := 8*5^(d+1)
def horizon (D : ℕ) := 16*breadth (D/2)*D

variable {s : Bool} {i n D : ℕ} {ε : ℝ}

theorem floor [FiniteDimensional ℂ E] {B : Experiment E} {y : E}
    (h : Close (device (phases s i)) B (input ()) y ε (horizon (finrank ℂ E)))
    (hm : Meets (stream s i) (2*n+1) (finrank ℂ E / 2)) :
    mass (2*n) ≤ ε := by
  let d := finrank ℂ E / 2
  by_contra! he
  have hh : 2*(d+1) ≤ finrank ℂ E := by
    apply count_pairs (K := breadth d) le_rfl
    intro l hl
    obtain ⟨j,hj,hv⟩ := hm
    obtain ⟨r,hr,hs⟩ := earlier_levels hv (by omega : j ≤ 2*n) l hl
    have ht : mass (2*n) ≤ mass r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hr 1)
    have hb := short_hit (K := breadth d) (by unfold breadth; positivity) (he.trans_le ht) h
    change Hits B (breadth d) (point (stream s i r)) at hb
    rwa [hs] at hb
  unfold d at hh
  omega

def Test (s : Bool) (i D : ℕ) (ε : ℝ) :=
  ∃ (B : Experiment (Register D)) (y : Register D),
    Close (device (phases s i)) B (input ()) y ε (horizon D)

theorem fixed (hl : tol n ≤ ε) (hh : ε < mass (2*n)) :
    Test s i D ε ↔ FitsAll s i n D := by
  constructor
  · rintro ⟨B,y,h⟩
    apply sufficient
    intro hm
    have hr : finrank ℂ (Register D) = D := by simp [Register]
    exact hh.not_ge (floor (B := B) (y := y) (by rwa [hr]) (by rwa [hr]))
  rintro ⟨B,x,_,he⟩
  exact ⟨B,x,fun w hw => (he _ w hw).trans hl⟩

theorem steady :
    Test s i D (tol n) ↔ FitsAt s i n D := by
  have he : tol n < mass (2*n) := by unfold tol; linarith [mass_pos (2*n)]
  exact (fixed le_rfl he).trans permanent.symm

theorem local_test (s : Bool) (i n D : ℕ) :
    (¬ Test s i D (tol n)) ↔ Control.Crosses s i (D/2) n := by
  rw [steady,fits_iff,not_not,Control.Crosses,Control.calibrated]

end QGCT.Resolution
