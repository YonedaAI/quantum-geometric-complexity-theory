module

public import QGCT.Chirality.Rounding

/-!
# Finite address input and finite alphabet output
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

def digits (n : ℕ) := 2*n+8
def ticks (n : ℕ) := 2^digits n

theorem clock_pos (n : ℕ) : 0 < ticks n := by unfold ticks; positivity

theorem scale_tick (n : ℕ) : (1:ℝ) / ticks n = mass (2*n) / 128 := by
  unfold ticks digits mass
  rw [show 2*n+8=2*n+1+7 by omega,Nat.cast_pow,Nat.cast_ofNat,pow_add,div_pow,one_pow]
  ring

variable (z : Word → Circle) (n j : ℕ)

def initial := ∑ l ∈ range (digits n), term z (turn j) l
def digital := pair (ticks n) (initial z n j)
def sensor := readPair (ticks n) (digital z n j)
def momentAt (A : Experiment E) (x : E) (j : ℕ) := ⟪x,run A x (turn j)⟫_ℂ

theorem size_initial : ‖initial z n j‖ ≤ 1 := by
  exact (norm_sum_le_of_le _ (n := mass) (fun _ _ => term_bound _ _ _)).trans
    (sum_le_hasSum _ (fun _ _ => (mass_pos _).le) normalized)

theorem signed_bits :
    |(digital z n j).1| ≤ (ticks n:ℤ) ∧ |(digital z n j).2| ≤ (ticks n:ℤ) :=
  fits_pair (size_initial z n j) (clock_pos _)

theorem deviation : ‖momentAt (device z) (input ()) j - sensor z n j‖ ≤
    3/128 * mass (2*n) := by
  have hs : ‖momentAt (device z) (input ()) j - initial z n j‖ ≤ (1:ℝ) / ticks n := by
    have hh := tail_bound z (turn j) (digits n)
    rw [div_pow,one_pow] at hh
    rw [ticks,Nat.cast_pow,Nat.cast_ofNat]
    exact hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (initial z n j) _).trans
    ((add_le_add hs (complex_roundoff _ (clock_pos _))).trans ?_)
  rw [show (2:ℝ) / ticks n = 2 * (1 / ticks n) by ring,scale_tick]
  exact le_of_eq (by ring)

end QGCT.Chirality
