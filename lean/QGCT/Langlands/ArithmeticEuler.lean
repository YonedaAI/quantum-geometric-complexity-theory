module

public import QGCT.Langlands.ArithmeticPlaces
public import QGCT.Langlands.ArithmeticSeries

/-!
# Euler product on the affine line

For every complex scalar `a`, the product of the inverse local factors
`1 - (a X)^degree(P)` over the closed points of the affine line equals
`1 - q a X`. Every coefficient of order `n` stabilizes once the places of
degree at most `n` are included. Thus the identity is unconditional in
the coefficientwise topology of formal power series. There is no analytic
specialization of the variable here.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k]

/-- Point counting identifies each coefficient of the sum of the local
logarithmic derivatives. -/
theorem coeff_sum_slope (a : ℂ) (n : ℕ) (S : Finset (Place k))
    (hS : placesThrough k (n + 1) ⊆ S) :
    coeff n (∑ P ∈ S, slope a (degree P)) = coeff n (slope (Nat.card k * a) 1) := by
  rw [map_sum, coeff_slope, ite_eq_left (one_dvd _), Nat.cast_one, mul_one]
  simp_rw [coeff_slope]
  rw [← sum_filter, sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, sum_degree_dvd k
    (Nat.succ_pos n) S hS, Nat.cast_pow, mul_pow, mul_comm]

/-- Coefficientwise stabilization of the finite partial products. -/
theorem coeff_prod_linearFactor (a : ℂ) (n : ℕ) (S : Finset (Place k))
    (hS : placesThrough k n ⊆ S) :
    coeff n (∏ P ∈ S, linearFactor a (degree P)) =
      coeff n (linearFactor (Nat.card k * a) 1) := by
  refine coeff_eq_of_derivative (derivative_prod_factors S degree degree_pos a)
    (linearFactor_derivative _ Nat.one_pos) ?_ n ?_
  · rw [map_prod, linearFactor_constant _ Nat.one_pos]
    exact prod_eq_one fun P _ => linearFactor_constant _ (degree_pos P)
  · intro i hi
    refine coeff_sum_slope k a i S (fun P hp => hS ?_)
    rw [mem_placesThrough] at hp ⊢
    exact hp.trans hi

/-- The full product is independent of the ordering of the closed points. -/
theorem affine_hasProd (a : ℂ) :
    HasProd (fun P : Place k => linearFactor a (degree P))
      (linearFactor (Nat.card k * a) 1) := by
  change Tendsto (fun S : Finset (Place k) => ∏ P ∈ S, linearFactor a (degree P))
    atTop (𝓝 (linearFactor (Nat.card k * a) 1))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop (placesThrough k n)).mono fun S hS =>
    (coeff_prod_linearFactor k a n S hS).symm

theorem affine_euler_product (a : ℂ) :
    (∏' P : Place k, linearFactor a (degree P)) = 1 - C (Nat.card k * a) * X := by
  rw [(affine_hasProd k a).tprod_eq]
  simp [linearFactor]

/-- Simultaneous identity for any finite multiset of eigenvalues
presented as a family. -/
theorem affine_family_hasProd {W : Type*} [Fintype W] (a : W → ℂ) :
    HasProd (fun P : Place k => ∏ i, linearFactor (a i) (degree P))
      (∏ i, linearFactor (Nat.card k * a i) 1) :=
  hasProd_prod (f := fun i (P : Place k) => linearFactor (a i) (degree P))
    (fun i _ => affine_hasProd k (a i))

end QGCT.Langlands.Arithmetic
