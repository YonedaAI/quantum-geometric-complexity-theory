module

public import QGCT.Langlands.ArithmeticEuler
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrix Euler products by formal substitution

Substitute `X A` for `X` coefficientwise, then take determinants. The
resulting continuous multiplicative map transports the rank-one Euler
product to every square complex matrix, including nonsemisimple and
singular matrices. In particular every constant Frobenius parameter
gives the affine product with global denominator `det(1 - q X A)`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open PowerSeries Finset Filter Matrix
open scoped PowerSeries.WithPiTopology Topology

namespace QGCT.Langlands.Arithmetic

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Matrix-valued substitution with coefficient `aₙ A^n`. -/
def seriesAtMatrix (A : Matrix W W ℂ) :
    PowerSeries ℂ →+* Matrix W W (PowerSeries ℂ) where
  toFun f := Matrix.of fun i j => PowerSeries.mk fun n => coeff n f * (A ^ n) i j
  map_zero' := by
    ext i j n
    simp
  map_one' := by
    ext i j n
    by_cases hi : i = j
    · subst j
      by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
    · by_cases hn : n = 0 <;> simp [hn, hi, PowerSeries.coeff_one]
  map_add' f g := by
    ext i j n
    simp [add_mul]
  map_mul' f g := by
    ext i j n
    simp only [Matrix.of_apply, Matrix.mul_apply, coeff_mk, coeff_mul, map_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset W))]
    refine sum_congr rfl fun z hz => ?_
    have he := Finset.mem_antidiagonal.mp hz
    rw [show A ^ n = A ^ z.1 * A ^ z.2 from he ▸ pow_add A z.1 z.2, Matrix.mul_apply,
      Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring

@[simp] theorem coeff_seriesAtMatrix (A : Matrix W W ℂ) (f : PowerSeries ℂ)
    (i j : W) (n : ℕ) :
    coeff n (seriesAtMatrix A f i j) = coeff n f * (A ^ n) i j :=
  PowerSeries.coeff_mk n (fun h => coeff h f * (A ^ h) i j)

theorem continuous_seriesAtMatrix (A : Matrix W W ℂ) : Continuous (seriesAtMatrix A) := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_seriesAtMatrix]
  exact ((PowerSeries.WithPiTopology.continuous_coeff ℂ n).mul continuous_const).continuousAt

/-- Determinants commute with the finite partial products, and hence
with the coefficientwise limit. -/
def determinantSubstitution (A : Matrix W W ℂ) : PowerSeries ℂ →* PowerSeries ℂ :=
  Matrix.detMonoidHom.comp (seriesAtMatrix A).toMonoidHom

theorem continuous_determinantSubstitution (A : Matrix W W ℂ) :
    Continuous (determinantSubstitution A) :=
  (continuous_seriesAtMatrix A).matrix_det

theorem seriesAtMatrix_linearFactor (A : Matrix W W ℂ) (a : ℂ) (d : ℕ) :
    seriesAtMatrix A (linearFactor a d) =
      1 - (C (a ^ d) * X ^ d) • (A ^ d).map C := by
  rw [linearFactor, map_sub, map_one]
  congr 1
  ext i j n
  rw [coeff_seriesAtMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, coeff_mul_C,
    coeff_C_mul_X_pow]
  by_cases hn : n = d <;> simp [hn]

/-- Formal determinant `det(1 - X^d U)` with complex matrix coefficients. -/
def inverseFactor (U : Matrix W W ℂ) (d : ℕ) : PowerSeries ℂ :=
  (1 - (X : PowerSeries ℂ) ^ d • U.map C).det

/-- Global inverse L-series for the affine line. -/
def affineDenominator (q : ℕ) (A : Matrix W W ℂ) : PowerSeries ℂ :=
  (1 - (C (q : ℂ) * X) • A.map C).det

theorem determinantSubstitution_local (A : Matrix W W ℂ) (d : ℕ) :
    determinantSubstitution A (linearFactor 1 d) = inverseFactor (A ^ d) d := by
  change (seriesAtMatrix A (linearFactor 1 d)).det = _
  simp [seriesAtMatrix_linearFactor, inverseFactor]

theorem determinantSubstitution_global (A : Matrix W W ℂ) (q : ℕ) :
    determinantSubstitution A (linearFactor q 1) = affineDenominator q A := by
  change (seriesAtMatrix A (linearFactor q 1)).det = _
  simp [seriesAtMatrix_linearFactor, affineDenominator]

variable (k : Type*) [Field k] [Fintype k]

/-- The affine Euler product for an arbitrary constant matrix. -/
theorem affine_matrix_hasProd (A : Matrix W W ℂ) :
    HasProd (fun P : Place k => inverseFactor (A ^ degree P) (degree P))
      (affineDenominator (Nat.card k) A) := by
  have he := (affine_hasProd k 1).map (determinantSubstitution A)
    (continuous_determinantSubstitution A)
  simpa only [Function.comp_def, mul_one, determinantSubstitution_local,
    determinantSubstitution_global] using he

theorem affine_matrix_euler_product (A : Matrix W W ℂ) :
    (∏' P : Place k, inverseFactor (A ^ degree P) (degree P)) =
      affineDenominator (Nat.card k) A :=
  (affine_matrix_hasProd k A).tprod_eq

end QGCT.Langlands.Arithmetic
