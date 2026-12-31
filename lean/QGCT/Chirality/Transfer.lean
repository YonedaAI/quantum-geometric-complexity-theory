module

public import QGCT.Chirality.Linear

/-!
# Exact minimum noisy memory from a linear number of scalar readings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Torsion (Meets stream)
open QGCT.Frobenius

def PossibleAt (s : Bool) (i D : ℕ) (ε : ℝ) :=
  ∃ (B : Experiment (Register D)) (y : Register D),
    Samples (device (label s i)) B (input ()) y (period (D/2)) ε

variable {s : Bool} {i n D : ℕ} {ε : ℝ}

theorem sample_all (h : Admits (label s i) D ε) : PossibleAt s i D ε := by
  obtain ⟨B,x,_,hh⟩ := h
  exact ⟨B,x,fun j _ => hh _ (turn j) le_rfl⟩

theorem sample_needs (he : ε < mass (2*n) * (4/5)) (hε : 0 ≤ ε)
    (h : PossibleAt s i D ε) : ¬ Meets (stream s i) (2*n+1) (D/2) := by
  rintro hm
  obtain ⟨B,y,hs⟩ := h
  have hh := necessary hm hε he hs
  simp [Register] at hh
  omega

theorem uniform_fit (hl : tol n ≤ ε) (h : ¬ Meets (stream s i) (2*n+1) (D/2)) :
    Admits (label s i) D ε := by
  obtain ⟨B,x,hx,he⟩ := sufficient clock h
  exact ⟨B,x,hx,fun N w hw => (he N w hw).trans hl⟩

theorem exact_test (hl : tol n ≤ ε) (he : ε < mass (2*n) * (4/5)) :
    (PossibleAt s i D ε ↔ Admits (label s i) D ε) ∧
    (PossibleAt s i D ε ↔ 2 * Blocks.highest (stream s i) (2*n+1) ≤ D) ∧
    (PossibleAt s i D ε ↔ Test s i D ε) := by
  have hh : PossibleAt s i D ε ↔ ¬ Meets (stream s i) (2*n+1) (D/2) :=
    ⟨sample_needs he ((tol_pos _).le.trans hl),fun h => sample_all (uniform_fit hl h)⟩
  refine ⟨⟨fun h => uniform_fit hl (hh.mp h),sample_all⟩,?_,?_⟩
  · rw [hh,Blocks.meets_iff]
    omega
  have he' : ε < mass (2*n) := by linarith [mass_pos (2*n)]
  rw [fixed hl he',← permanent,fits_iff,hh]

theorem canonical (s : Bool) (i n D : ℕ) :
    PossibleAt s i D (tol n) ↔ FitsAt s i n D :=
  ((exact_test le_rfl (by unfold tol; linarith [mass_pos (2*n)] :
    tol n < mass (2*n) * (4/5))).2.2).trans steady

theorem transfer (s : Bool) (i n D : ℕ) (k : Type*) [Field k] [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    (¬ PossibleAt s i D (tol n)) ↔ Detects (board s i (2*n+1) (D/2) k p) := by
  rw [canonical,fits_iff,not_not,exact_board]

def Unbounded (s : Bool) (i : ℕ) :=
  ∀ D, ∃ n, ¬ PossibleAt s i D (tol n)

theorem equivalent (s : Bool) (i : ℕ) : Unbounded s i ↔ Control.every s i := by
  simp only [Unbounded,canonical,fits_iff,not_not,Control.every,Control.Crosses,Control.calibrated]
  constructor
  · intro h d
    simpa using h (2*d)
  exact fun h D => h (D/2)

theorem binary :
    ∃ (C : Cycle) (j : ℕ), Decides j C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Unbounded false j) ∧
      (Unbounded false j ↔ MaximalMemory false j) ∧
      (∀ n D, (¬ PossibleAt false j D (tol n)) ↔
        Detects (board false j (2*n+1) (D/2) (ZMod 2) 2)) := by
  obtain ⟨C,j,hj,hp,hm,he,_⟩ := Resolution.binary
  have hh := (equivalent false j).trans he.symm
  exact ⟨C,j,hj,hp.trans hh.symm,hh.trans hm,fun _ _ => transfer _ _ _ _ _ _⟩

end QGCT.Chirality
