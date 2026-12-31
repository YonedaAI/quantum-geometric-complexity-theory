module

public import QGCT.Resolution.Atoms
public import QGCT.Lacunary.Occurrences

/-!
# A uniform error bound for dropping late phase changes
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

variable (f : ℕ → Circle) (s : Bool) (i n : ℕ)

def clip (v : Word) : Circle :=
  if index v ≤ 2*n then (f ∘ level s i) v else f 0

theorem preserve {j : ℕ} (hj : j < 2*n+4) (hn : j ≠ 2*n+2) :
    clip f s i n (word j) = (f ∘ level s i) (word j) := by
  rw [clip,index_word]
  split
  · rfl
  change f 0 = f (Torsion.stream s i j)
  obtain rfl|rfl : j = 2*n+1 ∨ j = 2*(n+1)+1 := by omega
  · rw [Lacunary.silent]
  · rw [Lacunary.silent]

variable (w : List Bool)

theorem near :
    ‖(∑ j ∈ range (2*n+4), term (f ∘ level s i) w j) -
      ∑ j ∈ range (2*n+4), term (clip f s i n) w j‖ ≤ 2 * mass (2*n+2) := by
  rw [← sum_sub_distrib,sum_eq_single_of_mem (2*n+2) (mem_range.mpr (by omega))]
  · rw [two_mul (mass _)]
    exact (norm_sub_le _ _).trans (add_le_add (term_bound _ _ _) (term_bound _ _ _))
  intro j hj hn
  simp only [term,preserve f s i n (mem_range.mp hj) hn,sub_self]

theorem accurate : ‖signal (f ∘ level s i) () () w - signal (clip f s i n) () () w‖ ≤ tol n := by
  let M := 2*n+4
  let u := ∑ j ∈ range M, term (f ∘ level s i) w j
  let g := ∑ j ∈ range M, term (clip f s i n) w j
  let a := signal (f ∘ level s i) () () w
  let b := signal (clip f s i n) () () w
  calc
    ‖a - b‖ ≤ ‖a - u‖ + ‖u - b‖ := norm_sub_le_norm_sub_add_norm_sub a u b
    _ ≤ ‖a - u‖ + (‖u - g‖ + ‖b - g‖) := by
      rw [norm_sub_rev b g]
      exact add_le_add_right (norm_sub_le_norm_sub_add_norm_sub u g b) _
    _ ≤ (1/2:ℝ)^M + (2 * mass (2*n+2) + (1/2:ℝ)^M) :=
      add_le_add (tail_bound _ _ M) (add_le_add (near f s i n w) (tail_bound _ _ M))
    _ = tol n := by
      unfold tol mass
      rw [show M = 2*n+1+3 by unfold M; omega,show 2*n+2+1 = 2*n+1+2 by omega,
        pow_add _ (2*n+1) 3,pow_add _ (2*n+1) 2]
      ring

end QGCT.Resolution
