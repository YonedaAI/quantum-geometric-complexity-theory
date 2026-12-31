module

public import QGCT.Langlands.ArithmeticProbe
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# First nonconstant coefficient at a closed point

At degree `d` the coefficient of `X^d` is minus the trace of the local
Frobenius. Its equality criterion for tensor-induced sign characters
is stable under taking any further powers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The local denominator is a substitution into the ordinary determinant. -/
theorem inverseFactor_expand (A : Matrix W W ℂ) {d : ℕ} (hd : d ≠ 0) :
    inverseFactor A d = PowerSeries.expand d hd (affineDenominator 1 A) := by
  let φ := (PowerSeries.expand d hd (R := ℂ)).toRingHom
  have he : φ.mapMatrix ((C (↑(1 : ℕ) : ℂ) * X) • A.map C) =
      (X : PowerSeries ℂ) ^ d • A.map C := by
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, expand_C, expand_X]
    simp
  change _ = φ (affineDenominator 1 A)
  rw [inverseFactor, affineDenominator, RingHom.map_det, map_sub, map_one, he]

theorem coeff_inverseFactor_degree (A : Matrix W W ℂ) {d : ℕ} (hd : d ≠ 0) :
    coeff d (inverseFactor A d) = -A.trace := by
  have hh := coeff_expand_mul d hd (affineDenominator 1 A) 1
  rw [inverseFactor_expand A hd]
  simpa using hh

theorem phase_trace_pow_eq_iff (f g : W → Bool) {j : ℕ} (hj : j ≠ 0) :
    (Phase.matrix f).trace ^ j = (Phase.matrix g).trace ^ j ↔
      Phase.count f = Phase.count g ∨ (Even j ∧ Phase.count f + Phase.count g = Fintype.card W) := by
  let a (u : W → Bool) : ℝ := Fintype.card W - 2 * (Phase.count u : ℝ)
  have ha (u : W → Bool) : (Phase.matrix u).trace ^ j = (↑(a u ^ j) : ℂ) := by
    rw [Phase.trace_eq]
    simp [a]
  rw [ha, ha, Complex.ofReal_injective.eq_iff, pow_eq_pow_iff_of_ne_zero hj, and_comm]
  refine or_congr ?_ (and_congr_right fun _ => ?_)
  · simp [a]
  · unfold a
    constructor
    · intro he
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_add]
      linarith
    · intro he
      have h' : (Phase.count f : ℝ) + Phase.count g = Fintype.card W := by exact_mod_cast he
      linarith

/-- Return exponents at multiples of the degree are multiples of the
original return exponent. -/
theorem return_exponent_dvd {r : ℕ} (hr : 0 < r) (d j : ℕ) :
    d / Nat.gcd r d ∣ (d * j) / Nat.gcd r (d * j) := by
  have hp := Nat.gcd_pos_of_pos_left d hr
  apply (Nat.coprime_div_gcd_div_gcd hp).symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [← _root_.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left r d),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right r d)]
  refine (dvd_mul_right d j).trans ?_
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_right r (d * j))
  conv_lhs => rw [← he]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) dvd_rfl

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- Exact trace classification at every power of Frobenius. -/
theorem induced_power_trace_iff (f g : W → Bool) (d : ℕ) :
    (s.induce (probeParameter h f) (frob k p m ^ d)).val.trace =
      (t.induce (probeParameter h g) (frob k p m ^ d)).val.trace ↔
    Even (d / Nat.gcd H.index d) ∨ Phase.count f = Phase.count g ∨
      (Even d ∧ Phase.count f + Phase.count g = Fintype.card W) := by
  rw [induce_trace_power (frob_generates k p m), induce_trace_power (frob_generates k p m)]
  change ((probeParameter h f (returnFrob k p m H ^ _)).val.trace) ^ _ =
    ((probeParameter h g (returnFrob k p m H ^ _)).val.trace) ^ _ ↔ _
  rw [map_pow,map_pow,probeParameter_return,probeParameter_return]
  have hr : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  rcases Nat.even_or_odd' (d / Nat.gcd H.index d) with ⟨j,hj|hj⟩
  · rw [hj,pow_mul,pow_mul,phaseUnit_sq,phaseUnit_sq,one_pow]
    simp
  · have ho : ¬ Even (d / Nat.gcd H.index d) := by simp [hj]
    have he : Even d ↔ Even (Nat.gcd H.index d) := by
      have hx := Nat.even_mul (m := Nat.gcd H.index d) (n := d / Nat.gcd H.index d)
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), or_iff_left ho] at hx
    rw [or_iff_right ho, hj, pow_succ, pow_succ, pow_mul, pow_mul, phaseUnit_sq, phaseUnit_sq,
      one_pow, one_mul, one_mul, phaseUnit_val, phaseUnit_val, he,
      phase_trace_pow_eq_iff _ _ (Nat.gcd_pos_of_pos_left d hr).ne']

theorem induced_power_trace_stable (f g : W → Bool) (d j : ℕ)
    (he : (s.induce (probeParameter h f) (frob k p m ^ d)).val.trace =
      (t.induce (probeParameter h g) (frob k p m ^ d)).val.trace) :
    (s.induce (probeParameter h f) (frob k p m ^ (d * j))).val.trace =
      (t.induce (probeParameter h g) (frob k p m ^ (d * j))).val.trace := by
  rw [induced_power_trace_iff] at he ⊢
  rcases he with he|he|⟨he,hc⟩
  · have hr : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
    exact Or.inl (he.trans_dvd (return_exponent_dvd hr d j))
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨he.mul_right j,hc⟩)

end QGCT.Langlands.Arithmetic
