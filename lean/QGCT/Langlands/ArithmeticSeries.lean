module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

/-!
# Formal local factors and their logarithmic derivatives

Work in complex formal power series. The denominator of the rank-one
factor of degree `d` and eigenvalue `a` is `1 - a^d X^d`. Its logarithmic
derivative has coefficients supported on multiples of `d`. The product
rule yields a sum over closed points, and the derivative equation
determines each coefficient from strictly earlier coefficients.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open PowerSeries Finset Filter

namespace QGCT.Langlands.Arithmetic

/-- Inverse local factor for one Frobenius eigenvalue. -/
def linearFactor (a : ℂ) (d : ℕ) : PowerSeries ℂ :=
  1 - C (a ^ d) * X ^ d

/-- Coefficient `n-1` is `-d a^n` if `d` divides `n`, and zero otherwise. -/
def slope (a : ℂ) (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if d ∣ n + 1 then -(a ^ (n + 1) * d) else 0

@[simp] theorem coeff_slope (a : ℂ) (d n : ℕ) :
    coeff n (slope a d) = if d ∣ n + 1 then -(a ^ (n + 1) * d) else 0 :=
  PowerSeries.coeff_mk _ _

theorem linearFactor_constant (a : ℂ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (linearFactor a d) = 1 := by
  simp [linearFactor, zero_pow hd.ne']

theorem linearFactor_derivative (a : ℂ) {d : ℕ} (hd : 0 < d) :
    derivative (linearFactor a d) = slope a d * linearFactor a d := by
  rw [linearFactor, map_sub, derivative_one, derivative_C_mul_X_pow, zero_sub,
    mul_sub, mul_one, ← mul_assoc]
  ext n
  rw [map_neg, coeff_C_mul_X_pow, map_sub, coeff_mul_X_pow', coeff_slope]
  rcases lt_trichotomy (n + 1) d with h | h | h
  · have hn : ¬ d ∣ n + 1 := fun ht => h.not_ge (Nat.le_of_dvd (Nat.succ_pos n) ht)
    simp [hn, show ¬ d ≤ n by omega, show n ≠ d - 1 by omega]
  · subst d
    simp
  · have hdn : d ≤ n := by omega
    rw [ite_eq_left hdn, coeff_mul_C, coeff_slope,
      show n - d + 1 = n + 1 - d by omega,
      ite_eq_right (show n ≠ d - 1 by omega)]
    simp only [Nat.dvd_sub_iff_left (show d ≤ n + 1 by omega) (dvd_refl d)]
    by_cases hdiv : d ∣ n + 1
    · simp only [hdiv, ite_true]
      have he : a ^ (n + 1 - d) * a ^ d = a ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [← he]
      ring
    · simp [hdiv]

/-- Finite products transform logarithmic derivatives into ordinary sums. -/
theorem derivative_prod_factors {I : Type*} (s : Finset I) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (a : ℂ) :
    derivative (∏ i ∈ s, linearFactor a (d i)) =
      (∑ i ∈ s, slope a (d i)) * ∏ i ∈ s, linearFactor a (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      linearFactor_derivative a (hd i), ih]
    ring

/-- Matching logarithmic derivatives through order `n-1` and a common
constant term give matching series through order `n`. -/
theorem coeff_eq_of_derivative {F G A B : PowerSeries ℂ}
    (hf : derivative F = A * F) (hg : derivative G = B * G)
    (hc : constantCoeff F = constantCoeff G) (n : ℕ)
    (hs : ∀ i < n, coeff i A = coeff i B) : coeff n F = coeff n G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have he : coeff n (derivative F) = coeff n (derivative G) := by
        rw [hf, hg, coeff_mul, coeff_mul]
        refine sum_congr rfl fun z hz => ?_
        have hz' := Finset.mem_antidiagonal.mp hz
        rw [hs z.1 (by omega), ih z.2 (by omega) (fun i hi => hs i (by omega))]
      rw [coeff_derivative, coeff_derivative] at he
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0) he

end QGCT.Langlands.Arithmetic
