module

public import QGCT.Interference.Transport
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

/-!
# A single transcendental phase gives a unitary at every stage
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

open scoped ComplexConjugate
open Polynomial
def turn := Complex.exp Complex.I

theorem modulus : conj turn * turn = 1 := by
  rw [turn,← Complex.exp_conj,Complex.conj_I,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

theorem turn_transcendental : Transcendental ℚ turn := by
  intro h
  exact Complex.transcendental_exp Complex.I_ne_zero (Complex.isIntegral_I ℤ).isAlgebraic
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h)

def rotate (g : Stage α X) := (1 : Matrix X X ℂ) + (turn - 1) • projection S g

theorem spin (g : Stage α X) :
    (rotate S g)ᴴ * rotate S g = 1 := by
  have hn : (turn-1) + (conj turn-1) + (conj turn-1)*(turn-1) = 0 := by
    linear_combination modulus
  rw [rotate,conjTranspose_add,conjTranspose_one,conjTranspose_smul,adjoint,
    Complex.star_def,map_sub,map_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,proj_square,smul_smul]
  rw [←add_assoc,add_assoc 1,←add_smul,add_assoc,←add_smul,hn,zero_smul,add_zero]

theorem walk_unitary (D : Network α X) :
    (transport (rotate S) D)ᴴ * transport (rotate S) D = 1 := by
  induction D with
  | nil => simp
  | cons g D ih =>
    rw [transport_cons,conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (transport _ _)ᴴ,
      ih,Matrix.one_mul,spin]

theorem walk_local (D : Network α X) (s t : X) (h : transport (rotate S) D t s ≠ 0) :
    t ∈ reach S D {s} := by
  apply localized S _ _ D s t h
  intro g y x he
  by_contra ha
  have hn : y ≠ x := by rintro rfl;exact ha rfl
  exact he (by simp [rotate,projection,mean,ha,hn])
end QGCT.Interference
