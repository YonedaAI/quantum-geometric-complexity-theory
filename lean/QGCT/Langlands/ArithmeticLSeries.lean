module

public import QGCT.Langlands.ArithmeticResidue
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Reciprocal Euler products and the first trace

Inversion of a unit power series through order `n` only uses its
coefficients through that order. This proves convergence of the product
of the local L-factors directly. Its value is the reciprocal of the
reversed characteristic polynomial of `q A`, with linear coefficient
`q trace A`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open PowerSeries Finset Filter Matrix FiniteField
open scoped PowerSeries.WithPiTopology Topology

namespace QGCT.Langlands.Arithmetic

/-- Congruence of units through order `n` gives congruence of their reciprocals. -/
theorem coeff_reciprocal {F G R S : PowerSeries ℂ}
    (hf : R * F = 1) (hg : S * G = 1) (n : ℕ)
    (h : ∀ i ≤ n, coeff i F = coeff i G) :
    coeff n R = coeff n S := by
  have he : coeff n (R * S * F) = coeff n (R * S * G) := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun z hz => ?_
    have hsum := Finset.mem_antidiagonal.mp hz
    rw [h z.2 (by omega)]
  have h₁ : R * S * F = S := by rw [mul_comm R S, mul_assoc, hf, mul_one]
  have h₂ : R * S * G = R := by rw [mul_assoc, hg, mul_one]
  rw [h₁, h₂] at he
  exact he.symm

variable (k : Type*) [Field k] [Fintype k]

theorem coeff_prod_reciprocal (a : ℂ) (n : ℕ) (S : Finset (Place k))
    (hS : placesThrough k n ⊆ S) :
    coeff n (∏ P ∈ S, (linearFactor a (degree P))⁻¹) =
      coeff n (linearFactor (Nat.card k * a) 1)⁻¹ := by
  apply coeff_reciprocal (F := ∏ P ∈ S, linearFactor a (degree P))
    (G := linearFactor (Nat.card k * a) 1)
  · rw [← Finset.prod_mul_distrib]
    exact prod_eq_one fun P _ => PowerSeries.inv_mul_cancel _
      (by rw [linearFactor_constant _ (degree_pos P)]; exact one_ne_zero)
  · exact PowerSeries.inv_mul_cancel _
      (by rw [linearFactor_constant _ Nat.one_pos]; exact one_ne_zero)
  · intro i hi
    refine coeff_prod_linearFactor k a i S (fun P hp => hS ?_)
    rw [mem_placesThrough] at hp ⊢
    exact hp.trans hi

theorem affine_reciprocal_hasProd (a : ℂ) :
    HasProd (fun P : Place k => (linearFactor a (degree P))⁻¹)
      (linearFactor (Nat.card k * a) 1)⁻¹ := by
  change Tendsto (fun S : Finset (Place k) => ∏ P ∈ S, (linearFactor a (degree P))⁻¹)
    atTop (𝓝 (linearFactor (Nat.card k * a) 1)⁻¹)
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop (placesThrough k n)).mono fun S hS =>
    (coeff_prod_reciprocal k a n S hS).symm

variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem constant_det (A : Matrix W W ℂ) (t : PowerSeries ℂ)
    (ht : constantCoeff t = 0) :
    constantCoeff (1 - t • A.map C).det = 1 := by
  rw [RingHom.map_det, map_sub, map_one]
  have he : (constantCoeff (R := ℂ)).mapMatrix (t • A.map C) = 0 := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, ht]
  rw [he, sub_zero, Matrix.det_one]

theorem constant_inverseFactor (A : Matrix W W ℂ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (inverseFactor A d) = 1 :=
  constant_det A _ (by simp [hd.ne'])

@[simp] theorem constant_affineDenominator (q : ℕ) (A : Matrix W W ℂ) :
    constantCoeff (affineDenominator q A) = 1 :=
  constant_det A _ (by simp)

private theorem determinantSubstitution_inv (A : Matrix W W ℂ) {F : PowerSeries ℂ}
    (hf : constantCoeff F = 1) (hg : constantCoeff (determinantSubstitution A F) = 1) :
    determinantSubstitution A F⁻¹ = (determinantSubstitution A F)⁻¹ := by
  symm
  rw [PowerSeries.inv_eq_iff_mul_eq_one (hg ▸ one_ne_zero : constantCoeff
    (determinantSubstitution A F) ≠ 0), ← map_mul,
    PowerSeries.inv_mul_cancel _ (by rw [hf]; exact one_ne_zero), map_one]

/-- L-series of the affine line with constant Frobenius matrix `A`. -/
def affineL (q : ℕ) (A : Matrix W W ℂ) : PowerSeries ℂ := (affineDenominator q A)⁻¹

theorem affine_matrix_inverse_hasProd (A : Matrix W W ℂ) :
    HasProd (fun P : Place k => (inverseFactor (A ^ degree P) (degree P))⁻¹)
      (affineL (Nat.card k) A) := by
  have he := (affine_reciprocal_hasProd k 1).map (determinantSubstitution A)
    (continuous_determinantSubstitution A)
  have hl (P : Place k) :
      determinantSubstitution A (linearFactor 1 (degree P))⁻¹ =
        (inverseFactor (A ^ degree P) (degree P))⁻¹ := by
    rw [determinantSubstitution_inv _ (linearFactor_constant _ (degree_pos P))
      (by rw [determinantSubstitution_local, constant_inverseFactor _ (degree_pos P)]),
      determinantSubstitution_local]
  have hg : determinantSubstitution A (linearFactor (Nat.card k) 1)⁻¹ =
      affineL (Nat.card k) A := by
    rw [determinantSubstitution_inv _ (linearFactor_constant _ Nat.one_pos)
      (by rw [determinantSubstitution_global, constant_affineDenominator]),
      determinantSubstitution_global, affineL]
  simpa only [Function.comp_def, mul_one, hl, hg] using he

/-- Product over all closed points in the coefficientwise topology. -/
theorem affine_parameter_inverse_hasProd (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m] (ρ : Gal(Extension k p m / k) →* GL W ℂ) :
    HasProd (fun P : Place k => (inverseFactor (ρ (localFrob k p m P)).val (degree P))⁻¹)
      (affineL (Nat.card k) (ρ (frob k p m)).val) := by
  simp only [localFrob, map_pow, Units.val_pow_eq_pow_val]
  exact affine_matrix_inverse_hasProd k _

theorem affineDenominator_eq_charpolyRev (q : ℕ) (A : Matrix W W ℂ) :
    affineDenominator q A = (((q : ℂ) • A).charpolyRev : PowerSeries ℂ) := by
  have h : Polynomial.coeToPowerSeries.ringHom.mapMatrix
      ((Polynomial.X : Polynomial ℂ) • ((q : ℂ) • A).map Polynomial.C) =
      (C (q : ℂ) * X) • A.map C := by
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
    ring
  rw [affineDenominator, Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply,
    RingHom.map_det, map_sub, map_one, h]

@[simp] theorem coeff_one_affineDenominator (q : ℕ) (A : Matrix W W ℂ) :
    coeff 1 (affineDenominator q A) = -((q : ℂ) * A.trace) := by
  rw [affineDenominator_eq_charpolyRev, Polynomial.coeff_coe,
    Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_smul, smul_eq_mul]

@[simp] theorem coeff_one_affineL (q : ℕ) (A : Matrix W W ℂ) :
    coeff 1 (affineL q A) = (q : ℂ) * A.trace := by
  have he := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (affineDenominator q A)
    (by rw [constant_affineDenominator]; exact one_ne_zero))
  rw [PowerSeries.coeff_one_mul, PowerSeries.constantCoeff_inv, constant_affineDenominator,
    inv_one, mul_one, mul_one, coeff_one_affineDenominator, ← sub_eq_add_neg,
    PowerSeries.coeff_one, ite_eq_right Nat.one_ne_zero] at he
  exact sub_eq_zero.mp he

end QGCT.Langlands.Arithmetic
