module

public import QGCT.Lacunary.Classification
public import QGCT.Ensemble.Tail

/-!
# The binary transfer to numerical algebraic independence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
namespace QGCT.Lacunary

def Rich (v : Hilbert) (s : Bool) (i : ℕ) :=
  AlgebraicIndependent ℚ (fun d : ℕ => observe v s i (d+1))

def Universal (v : Hilbert) :=
  ∀ (s : Bool) {i : ℕ} {A : Set Word}, Decides i A →
    AlgebraicIndependent ℚ (fun d : Active s i => observe v s i (d.val+1))

theorem rich_iff {p : Law} (hp : Universal p.vector) (s : Bool) {i : ℕ} {A : Set Word}
    (hi : Decides i A) : Rich p.vector s i ↔ ¬ Easy s A := by
  rw [hi.unbounded_iff]
  constructor
  · intro h d
    cases d with
    | zero => exact zero_mem _ _
    | succ d =>
      by_contra hd
      exact (AlgebraicIndependent.transcendental h d).ne_zero (silence s _ hi p hd)
  intro h
  exact (hp s hi).comp (fun d => ⟨d,h _⟩) (fun _ _ he => congrArg Subtype.val he)

theorem universal (M : ℕ) : Universal (tilted M).vector :=
  fun s _ _ hi => active M s hi

theorem binary :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      ∀ M, Universal (tilted M).vector ∧
      (P encBits ≠ NP encBits ↔ Rich (tilted M).vector false i) ∧
      (Rich (tilted M).vector false i ↔ Ensemble.NullIndependent (reading false i)) := by
  obtain ⟨C,i,hi,hc,_,_⟩ := Ensemble.binary_uniform
  refine ⟨C,i,hi,fun M => ?_⟩
  have h := (rich_iff (universal M) false hi).trans
    ((Ensemble.null_iff false i).trans (Ensemble.full false hi)).symm
  exact ⟨universal M,hc.trans h.symm,h⟩

end QGCT.Lacunary
