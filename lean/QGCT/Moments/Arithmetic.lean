module

public import QGCT.Langlands.ArithmeticSinglePlace
public import QGCT.Moments.Experiment

/-!
# Recovering an empirical moment at one closed point

For even probes the trace has a fixed sign. At a place of degree d
the trace power therefore retains the full moment whenever the
return exponent d / gcd(index,d) is odd, even if d itself is even.
The criterion uses a coefficient of the actual local denominator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Cslib FiniteField PowerSeries
open QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

namespace QGCT.Moments.Probe

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) {n m k : ℕ}
    (D : Probe n m) (g : BooleanFunction n)

theorem euler_gain :
    coeff 1 (∏' P : Place F, (probeFactor h s (D.evenFlag g k) P)⁻¹) =
      -(Nat.card F : ℂ) * D.gain g k := by
  rw [probe_euler_product, coeff_one_probeL, D.gain_trace, mul_neg, neg_mul]

theorem below_euler :
    D.Below g k ↔ -2*(coeff 1 (∏' P : Place F,
      (probeFactor h s (D.evenFlag g k) P)⁻¹)).re < (Nat.card F:ℝ)*m^(2*k) := by
  have hp : 0 < (Nat.card F:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [D.euler_gain h s, Below, ← mul_lt_mul_iff_right₀ hp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring_nf

theorem local_gain (P : Place F) (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    ‖coeff (degree P) (probeFactor h s (D.evenFlag g k) P)‖ =
      D.gain g k ^ Nat.gcd H.index (degree P) := by
  rw [probeFactor, localFrob, coeff_inverseFactor_degree _ (degree_pos P).ne',
    norm_neg, induce_trace_power (frob_generates F p e)]
  change ‖((probeParameter h (D.evenFlag g k) (returnFrob F p e H ^
    (degree P / Nat.gcd H.index (degree P)))).val.trace) ^ _‖ = _
  obtain ⟨j,hj⟩ := hp
  rw [hj, map_pow, probeParameter_return, pow_succ, pow_mul, phaseUnit_sq,
    one_pow, one_mul, phaseUnit_val, D.gain_trace, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.gain_nonneg g)]

theorem below_place (P : Place F) (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    D.Below g k ↔
      (2:ℝ)^Nat.gcd H.index (degree P) *
        ‖coeff (degree P) (probeFactor h s (D.evenFlag g k) P)‖ <
      ((m:ℝ)^(2*k))^Nat.gcd H.index (degree P) := by
  rw [D.local_gain h s g P hp, ← mul_pow, pow_lt_pow_iff_left₀
    (mul_nonneg (by norm_num) (D.gain_nonneg g)) (by positivity)
    (Nat.gcd_pos_of_pos_right _ (degree_pos P)).ne']
  rfl

/-- At every other place the entire denominator loses the comparison. -/
theorem local_blind (P : Place F) (hp : Even (degree P / Nat.gcd H.index (degree P)))
    (D' : Probe n m) (g' : BooleanFunction n) :
    probeFactor h s (D.evenFlag g k) P = probeFactor h s (D'.evenFlag g' k) P :=
  (probeFactor_eq_iff _ _ _ _ _ _).mpr (Or.inl hp)

end QGCT.Moments.Probe
