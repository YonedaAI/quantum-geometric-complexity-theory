module

public import QGCT.Cycles.SatOrientationOrbit

/-!
# Changes of basis on actual coefficient arrays

The first array uses all input and witness twists of the verifier.
The second array uses the raw comparison at the first visible width.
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

open Anchor (characters incidence gaps)
open QGCT.Langlands.Arithmetic

def reciprocal (n : ℕ) := ((2:ℂ)^n)⁻¹ • characters n

theorem right_inverse (n : ℕ) : (characters n).transpose * reciprocal n = 1 := by
  rw [reciprocal,Matrix.mul_smul]
  ext S T
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    characters,Matrix.of_apply,walsh_dual,Fintype.card_fin,Matrix.one_apply]
  split <;> simp

theorem left_inverse (n : ℕ) : reciprocal n * (characters n).transpose = 1 := by
  rw [reciprocal,Matrix.smul_mul]
  ext x w
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    characters,Matrix.of_apply,Anchor.orthogonal,Matrix.one_apply]
  split <;> simp

def witnessMark (i : Fin n) : Coordinates n n := some (.inr i)

def marks (S T : Finset (Fin n)) : Finset (Coordinates n n) :=
  insert none (S.image inputMark ∪ T.image witnessMark)

theorem marks_formula (B : Description) (x w : BitString n) (S T : Finset (Fin n)) :
    walsh (label (rows B n) (x,w)) (marks S T) =
      phaseSign (rows B n x w) * (walsh x S * walsh w T) := by
  have ht : none ∉ S.image inputMark ∪ T.image witnessMark := by
    simp [inputMark,witnessMark]
  have hd : Disjoint (S.image inputMark) (T.image witnessMark) := by
    simp [Finset.disjoint_left,inputMark,witnessMark]
  have hi : Function.Injective (@inputMark n n) := by
    intro i j h
    simpa [inputMark] using h
  have hw : Function.Injective (@witnessMark n) := by
    intro i j h
    simpa [witnessMark] using h
  rw [walsh,marks,prod_insert ht,prod_union hd,prod_image hi.injOn,prod_image hw.injOn]
  rfl

def array (B : Description) (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  .of fun x w => phaseSign (rows B n x w)

theorem fourier (B : Description) (S T : Finset (Fin n)) :
    ((characters n).transpose * array B n * characters n) S T =
      walshMoment (label (rows B n)) univ (marks S T) := by
  simp only [walshMoment,Fintype.sum_prod_type,marks_formula,Matrix.mul_apply,
    Matrix.transpose_apply,characters,array,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro w _
  ring

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


def coefficients (B : Description) (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  .of fun S T => coeff 1 (wireL h s (label (rows B n)) (marks S T))

theorem coeff_eq (B : Description) (n : ℕ) :
    coefficients h s B n = (Nat.card k : ℂ) •
      ((characters n).transpose * array B n * characters n) := by
  ext S T
  simp only [coefficients,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,fourier,coeff_one_wireL]

theorem gap_orbit (hR : Legal R) {b : ℕ} (hb : 100 ≤ b) (n : ℕ) :
    Orbit (gaps h s t sat n) (gaps h s t (preserve hR b) n) := by
  rw [Anchor.matrix_forward,Anchor.matrix_forward]
  exact (((incidence_orbit ℂ hR hb n).change_basis (right_inverse n)
    (left_inverse n)).post (characters n)).scale _

end Orientation

end PrefixGeometry

end QGCT.Cycles
