module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Inverting the trace of a unit complex number
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open Polynomial

variable {R : Subalgebra ℚ ℂ} {z a : ℂ}

theorem quadratic (hz : z ≠ 0) (he : z + z⁻¹ = 2*a) (ha : a ∈ R) : IsIntegral R z := by
  let b : R := ⟨a,ha⟩
  refine ⟨X^2 - (C (2 * b) * X - 1),monic_X_pow_sub ?_,?_⟩
  · compute_degree!
  rw [← aeval_def,map_sub,map_pow,aeval_X,map_sub,map_mul,aeval_X,aeval_C,map_mul,
    map_ofNat,map_one]
  change z^2 - (2 * a * z - 1) = 0
  rw [← he,add_mul,inv_mul_cancel₀ hz]
  ring

theorem powers (hz : z ≠ 0) (he : z + z⁻¹ = 2*a) (ha : a ∈ R) (m : ℤ) :
    IsIntegral R (z^m) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact (quadratic hz he ha).pow n
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow]
    exact (quadratic (inv_ne_zero hz) (by rw [inv_inv,add_comm,he]) ha).pow _

theorem recover {n : ℤ} (hn : n ≠ 0) (hp : IsIntegral R (z^n)) (hm : IsIntegral R (z^(-n))) :
    IsIntegral R z := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hp
    rw [Int.ofNat_eq_natCast] at hn
    exact IsIntegral.of_pow (by omega : 0 < n) hp
  | negSucc n =>
    rw [Int.neg_negSucc,zpow_natCast] at hm
    exact IsIntegral.of_pow (Nat.succ_pos _) hm

theorem dependent {n : ℤ} (hn : n ≠ 0) (hp : IsIntegral R (z^n))
    (hm : IsIntegral R (z^(-n))) (he : z + z⁻¹ = 2*a) : IsAlgebraic R a := by
  have hi := recover hn hp hm
  have hj : IsIntegral R z⁻¹ := recover (z := z⁻¹) hn
    (by rwa [inv_zpow,← zpow_neg]) (by rwa [inv_zpow,← zpow_neg,neg_neg])
  have ha := (hi.add hj).isAlgebraic
  rw [he] at ha
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)) _ ha
  simpa using (isAlgebraic_natCast (R := R) (A := ℂ) 2)

end QGCT.Pulse
