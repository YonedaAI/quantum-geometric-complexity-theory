module

public import QGCT.Ensemble.Conjugators

/-!
# The exact trace range of qubit commutators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

def bracket (A X : Spin) := A * X * Aᴴ * Xᴴ

variable {A X : Spin} {z a b : ℂ}

theorem bracket_special (ha : Special A) (hx : Special X) : Special (bracket A X) :=
  ((ha.mul hx).mul ha.adjoint).mul hx.adjoint

theorem bracket_switch (Q : BasisChange) (A X : Spin) :
    switch Q (bracket A X) = bracket (switch Q A) (switch Q X) := by
  simp only [bracket,← Matrix.star_eq_conjTranspose,map_mul,map_star]

theorem bracket_entry (hz : ‖z‖ = 1) (a b : ℂ) :
    bracket (axis z) (frame a b) 0 0 = (‖a‖:ℂ)^2 + z^2*(‖b‖:ℂ)^2 := by
  have hz' := Complex.conj_mul' z
  rw [hz,Complex.ofReal_one,one_pow] at hz'
  rw [← Complex.conj_mul',← Complex.conj_mul']
  simp only [bracket,Matrix.mul_apply,Fin.sum_univ_two]
  simp [axis,frame]
  linear_combination a * conj a * hz'

theorem read_half (ha : Special A) : half A = (A 0 0).re := by
  calc
    half A = half (frame (A 0 0) (A 0 1)) := congrArg half ha.shape
    _ = _ := half_frame _ _

theorem diagonal_bracket (hz : ‖z‖ = 1) (hx : Special X) :
    half (bracket (axis z) X) = 1 - 2 * (1-z.re^2) * ‖X 0 1‖^2 := by
  rw [read_half (bracket_special (axis_special hz) hx)]
  have he : bracket (axis z) X 0 0 = (‖X 0 0‖:ℂ)^2 + z^2*(‖X 0 1‖:ℂ)^2 := by
    exact (congrArg (fun Y => bracket (axis z) Y 0 0) hx.shape).trans (bracket_entry hz _ _)
  rw [he,← Complex.ofReal_pow,← Complex.ofReal_pow,sq z,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re]
  linear_combination hx.unit - ‖X 0 1‖^2 * circle hz

theorem formula {Q : BasisChange} (ha : switch Q A = axis z) (hz : ‖z‖ = 1)
    (hx : Special X) :
    half (bracket A X) = 1 - 2 * (1-(half A)^2) * ‖switch Q X 0 1‖^2 := by
  rw [← half_switch Q,bracket_switch,ha,diagonal_bracket hz (switch_special _ hx),
    ← half_switch Q A,ha,half_axis]

end QGCT.Ensemble
