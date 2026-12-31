module

public import QGCT.Rotor.Exposure
public import QGCT.Blocks.Transfer

/-!
# A single degree-one probe controls all matrix norm inequalities

No analytic continuation is inferred from a finite cutoff. The
implication uses the initial segment property of the verifier band.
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

namespace QGCT.Rotor

open QGCT.Frobenius

variable (s : Bool) (i : ℕ)

def site (w : Word) := fiber (point (level s i w))

def Tested {I O : Type*} [Fintype I] [Fintype O] (p : Test I O) (C : ℝ) :=
  ∀ w, Bounds (site s i w) p C

def Saturated := ∀ C, Tested s i sumTest C → 4 ≤ C

def Complete :=
  ∀ (I O : Type) [Fintype I] [Fintype O] (p : Test I O) (C : ℝ), Tested s i p C →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Experiment E), Bounds A p C

theorem visible : Complete s i → Saturated s i := by
  intro h C ht
  exact (all_bound_iff C).mp fun z => h Unit Unit sumTest C ht Plane (fiber z)

variable {i} {A : Set Word} (hi : Decides i A)
include hi

theorem detects : Saturated s i → ¬Easy s A := by
  intro hs he
  obtain ⟨C,hc,h⟩ := finite_defect (hi.finite_iff.mpr he) ⟨0,zero_mem _ _⟩
  exact hc.not_ge (hs C fun w => h _ (Set.mem_range_self w))

theorem all_norms (ha : ¬Easy s A) {I O : Type*} [Fintype I] [Fintype O]
    {p : Test I O} {C : ℝ} (ht : Tested s i p C)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (X : Experiment V) :
    Bounds X p C := by
  apply rotation_universal _ X
  intro n
  obtain ⟨w,rfl⟩ := hi.full ha n
  exact ht w

theorem equivalent : Complete s i ↔ ¬Easy s A := by
  refine ⟨fun h => detects s hi (visible s i h),?_⟩
  intro h I O _ _ p C ht V _ _ X
  exact all_norms s hi h ht X

theorem linear_probe : Saturated s i ↔ Complete s i :=
  ⟨fun h => (equivalent s hi).mpr (detects s hi h),visible s i⟩

theorem norm_bridge : Saturated s i ↔ Blocks.Grows s i :=
  (linear_probe s hi).trans ((equivalent s hi).trans (Blocks.growth_iff s hi).symm)

omit hi in
theorem binary_norms :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Saturated false i) ∧
      (Saturated false i ↔ Complete false i) ∧
      (Complete false i ↔ Blocks.Maximal (ZMod 2) 2 false i) ∧
      (Complete false i ↔ activated (ZMod 2) 2 false i) := by
  obtain ⟨C,i,hi,_⟩ := binary
  have h := equivalent false hi
  have hs := linear_probe false hi
  exact ⟨C,i,hi,(not_congr C.easy_iff.symm).trans (hs.trans h).symm,hs,
    h.trans (Blocks.equivalent _ _ _ hi).symm,h.trans (activated_iff _ _ hi _).symm⟩

end QGCT.Rotor
