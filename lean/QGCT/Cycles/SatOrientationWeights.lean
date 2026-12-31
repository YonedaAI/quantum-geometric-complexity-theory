module

public import QGCT.Cycles.SatOrientationFourier

/-!
# Commuting input weights on arithmetic coefficient matrices
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Anchor (characters)
open QGCT.Langlands.Arithmetic

def weight (u : BitString n → ℂ) :=
  (characters n).transpose * Matrix.diagonal u * reciprocal n

theorem weight_symm (u : BitString n → ℂ) : (weight u).transpose = weight u := by
  rw [weight,reciprocal,Matrix.mul_smul,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.transpose_transpose,
    Matrix.mul_assoc]

theorem weight_mul (u v : BitString n → ℂ) :
    weight u * weight v = weight (fun x => u x * v x) := by
  rw [weight,weight,weight,Matrix.mul_assoc,← Matrix.mul_assoc (reciprocal n),
    ← Matrix.mul_assoc (reciprocal n),left_inverse,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc (characters n).transpose,
    Matrix.diagonal_mul_diagonal]

theorem weight_one (n : ℕ) : weight (fun _ : BitString n => 1) = 1 := by
  rw [weight,Matrix.diagonal_one,Matrix.mul_one,right_inverse]

theorem weight_commute (u v : BitString n → ℂ) : weight u * weight v = weight v * weight u := by
  rw [weight_mul,weight_mul]
  exact congrArg weight (funext fun x => mul_comm _ _)

theorem weight_twice (d : BitString n → ℂ) (h : ∀ x, d x * d x = 1) :
    weight d * weight d = 1 := by
  rw [weight_mul,funext h,weight_one]

def Relates (B D : Description) (n : ℕ) :=
  ∀ x v w : BitString n,
    (rows D n x v ^^ rows D n x w) = (rows B n x v ^^ rows B n x w)

theorem PairData.relates (h : PairData B D) (n : ℕ) : Relates B D n :=
  fun _ _ _ => h _ _ _

theorem phase_mul_self (b : Bool) : phaseSign b * phaseSign b = 1 := by
  cases b <;> simp [phaseSign]

theorem Relates.array_eq (h : Relates B D n) :
    ∃ d : BitString n → ℂ, (∀ x, d x * d x = 1) ∧
      array D n = Matrix.diagonal d * array B n := by
  let z : BitString n := fun _ => false
  refine ⟨fun x => phaseSign (rows D n x z ^^ rows B n x z),
    fun _ => phase_mul_self _,?_⟩
  ext x w
  have aux : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → a = ((b ^^ d) ^^ c) := by decide
  have he := aux _ _ _ _ (h x w z)
  rw [Matrix.diagonal_mul]
  simp only [array,Matrix.of_apply,he,phaseSign_xor]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem Relates.weighted (g : Relates B D n) :
    ∃ d : BitString n → ℂ, (∀ x, d x * d x = 1) ∧
      coefficients h t D n = weight d * coefficients h s B n := by
  obtain ⟨d,hd,he⟩ := g.array_eq
  refine ⟨d,hd,?_⟩
  rw [coeff_eq,coeff_eq,he,weight,Matrix.mul_smul,Matrix.mul_assoc _ (reciprocal n),
    ← Matrix.mul_assoc (reciprocal n),← Matrix.mul_assoc (reciprocal n),
    left_inverse,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem Relates.coeff_orbit (g : Relates B D n) :
    Orbit (coefficients h s B n) (coefficients h t D n) := by
  obtain ⟨d,hd,he⟩ := g.weighted h s t
  exact ⟨weight d,weight_twice d hd,he.symm⟩

def profile (B : Description) (u : BitString n → ℂ) :=
  (coefficients h s B n).transpose * weight u * coefficients h s B n

theorem Relates.profile_eq (g : Relates B D n) (u : BitString n → ℂ) :
    profile h s B u = profile h t D u := by
  obtain ⟨d,hd,he⟩ := g.weighted h s t
  rw [profile,profile,he,Matrix.transpose_mul,weight_symm,
    Matrix.mul_assoc _ (weight d),weight_commute,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (weight d) (weight d),weight_twice d hd,Matrix.mul_one]

theorem Relates.coeff_gram (g : Relates B D n) :
    (coefficients h s B n).transpose * coefficients h s B n =
      (coefficients h t D n).transpose * coefficients h t D n := by
  simpa only [profile,weight_one,Matrix.mul_one] using g.profile_eq h s t (fun _ => 1)

end Orientation

end PrefixGeometry

end QGCT.Cycles
