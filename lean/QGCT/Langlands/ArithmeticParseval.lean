module

public import QGCT.Langlands.ArithmeticDistance
public import Mathlib.Analysis.Complex.Norm

/-!
# Exact metric recovery from first coefficients

The full collection of input twists gives a scaled Euclidean embedding
of truth tables with the square root of Hamming distance. The proof uses
only finite character orthogonality.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open scoped ComplexConjugate

variable {L : Type*} [Fintype L] [DecidableEq L]

@[simp] theorem conj_phaseSign (b : Bool) : conj (phaseSign b) = phaseSign b := by
  cases b <;> simp [phaseSign]

@[simp] theorem conj_inputMoment (f : (L → Bool) → Bool) (S : Finset L) :
    conj (inputMoment f S) = inputMoment f S := by simp [inputMoment, walsh]

/-- Walsh inversion on a full truth table. -/
theorem inputMoment_inversion (f : (L → Bool) → Bool) (x : L → Bool) :
    ∑ S ∈ (univ : Finset L).powerset, inputMoment f S * walsh x S =
      (2 : ℂ) ^ Fintype.card L * phaseSign (f x) := by
  simp only [inputMoment, sum_mul, _root_.mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, walsh_orthogonality]
  simp only [mem_univ, forall_const, ← funext_iff, card_univ, mul_ite, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), mul_comm]

private theorem moment_pairing (f : (L → Bool) → Bool) (u : (L → Bool) → ℂ) :
    ∑ S ∈ (univ : Finset L).powerset, inputMoment f S * (∑ x, u x * walsh x S) =
      (2 : ℂ) ^ Fintype.card L * ∑ x, u x * phaseSign (f x) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_left_comm (inputMoment f _) (u x), ← mul_sum, inputMoment_inversion]
  exact mul_left_comm _ _ _

theorem inputMoment_distance (f g : (L → Bool) → Bool) :
    ∑ S ∈ (univ : Finset L).powerset, (inputMoment f S - inputMoment g S) ^ 2 =
      4 * (2 : ℂ) ^ Fintype.card L * tableDistance f g := by
  let u (x : L → Bool) := phaseSign (f x) - phaseSign (g x)
  have he (S : Finset L) : (inputMoment f S - inputMoment g S) ^ 2 =
      inputMoment f S * (∑ x, u x * walsh x S) -
      inputMoment g S * (∑ x, u x * walsh x S) := by
    rw [← sub_mul, pow_two]
    congr 1
    simp only [u, inputMoment, sub_mul, sum_sub_distrib]
  simp_rw [he]
  rw [sum_sub_distrib, moment_pairing, moment_pairing, ← mul_sub, ← sum_sub_distrib,
    mul_comm 4, _root_.mul_assoc]
  congr 1
  rw [tableDistance, card_filter, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  unfold u
  cases f x <;> cases g x <;> norm_num [phaseSign]

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem inputL_inversion (f : (L → Bool) → Bool) (x : L → Bool) :
    ∑ S ∈ (univ : Finset L).powerset, coeff 1 (inputL h s f S) * walsh x S =
      (Nat.card k : ℂ) * (2 ^ Fintype.card L * phaseSign (f x)) := by
  simp_rw [coeff_one_inputL, _root_.mul_assoc]
  rw [← mul_sum, inputMoment_inversion]

/-- The exact squared distance of the first-coefficient vectors. -/
theorem inputL_parseval (f g : (L → Bool) → Bool) :
    ∑ S ∈ (univ : Finset L).powerset,
        ‖coeff 1 (inputL h s f S) - coeff 1 (inputL h t g S)‖ ^ 2 =
      4 * (Nat.card k : ℝ) ^ 2 * 2 ^ Fintype.card L * tableDistance f g := by
  apply Complex.ofReal_injective
  simp_rw [Complex.sq_norm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    coeff_one_inputL, map_sub, map_mul, map_natCast, conj_inputMoment, ← pow_two, ← mul_sub,
    mul_pow]
  rw [← mul_sum, inputMoment_distance]
  push_cast
  ring

/-- At least one twist has first-coefficient gap of size at least
`2q` times the square root of the number of disagreements. -/
theorem exists_large_inputL_gap (f g : (L → Bool) → Bool) :
    ∃ S : Finset L, 4 * (Nat.card k : ℝ) ^ 2 * tableDistance f g ≤
      ‖coeff 1 (inputL h s f S) - coeff 1 (inputL h t g S)‖ ^ 2 := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (powerset_nonempty (univ : Finset L)) (fun S _ => hn S)
  rw [inputL_parseval, sum_const, nsmul_eq_mul, card_powerset, card_univ] at hh
  push_cast at hh
  exact hh.ne (by ring)

end QGCT.Langlands.Arithmetic
