module

public import QGCT.Batch.Savings
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Polynomial distortion and finite sequential batches

The ordinary circuit and the price may depend on the target. Only the
factor is common to all functions of a given length. The equivalences are
nonuniform. They do not assume the existence of an efficient compiler.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter

variable {n d : ℕ}

/-- A unit charge for leaving the input pool. -/
def unitPrice (n : ℕ) : SubmodPrice n 1 where
  value S := if S ⊆ inputs n then 0 else 1
  mono S T h := by
    by_cases ht : T ⊆ inputs n
    · simp [ht, h.trans ht]
    simp [ht]
    split <;> decide
  free := by simp
  submod S T := by
    by_cases hs : S ⊆ inputs n
    · have hi : S ∩ T ⊆ inputs n := Set.inter_subset_left.trans hs
      by_cases ht : T ⊆ inputs n
      · simp [hs, ht, hi, Set.union_subset hs ht]
      simp [hs, ht, hi]
    by_cases ht : T ⊆ inputs n
    · have hi : S ∩ T ⊆ inputs n := Set.inter_subset_right.trans ht
      simp [hs, ht, hi]
    simp only [ite_eq_right hs, ite_eq_right ht]
    split_ifs <;> decide
  step _ _ _ _ := by split_ifs <;> decide

/-- This bound lets a polynomial absorb arbitrary finite exceptional
lengths, even for functions of zero gate cost. -/
theorem finite_factor (T : Pool n) : HasFactor T (poolCost (Set.univ : Pool n)) := by
  refine ⟨1, Nat.one_pos, unitPrice n, ?_⟩
  by_cases h : T ⊆ inputs n
  · have hu := (optimalPrice n).mono h
    rw [(optimalPrice n).free] at hu
    change poolCost T ≤ 0 at hu
    simp [Nat.eq_zero_of_le_zero hu]
  · simp [unitPrice, h]
    exact (optimalPrice n).mono (Set.subset_univ T)

/-- The polynomial distortion question for ordinary Boolean circuits. -/
def PolynomialDistortion : Prop :=
  ∃ D : ℕ → ℕ, PolynomiallyBounded D ∧
    ∀ (n : ℕ) (f : BooleanFunction n), HasFactor {f} (D n)

theorem polynomial_iff_eventual :
    PolynomialDistortion ↔ ∃ e m : ℕ, ∀ n ≥ m, ∀ f : BooleanFunction n, HasFactor {f} (n^e) := by
  constructor
  · rintro ⟨D, ⟨e, he⟩, h⟩
    obtain ⟨m, hm⟩ := eventually_atTop.mp he
    exact ⟨e, m, fun n hn f => (h n f).mono (hm n hn)⟩
  · rintro ⟨e, m, h⟩
    let D := fun n => if m ≤ n then n^e else poolCost (Set.univ : Pool n)
    refine ⟨D, ⟨e, eventually_atTop.mpr ⟨m, fun n hn => ?_⟩⟩, fun n f => ?_⟩
    · simp [D, hn]
    · unfold D
      split
      · exact h n ‹_› f
      · exact finite_factor _

theorem singleton_factor_iff_runs (f : BooleanFunction n) :
    HasFactor {f} d ↔ ∀ N c, Produces {f} N c →
      N * complexity interpretation (single f) ≤ d * c := by
  rw [← singleton_cost_one, batchCost_one, hasFactor_iff_runs]

/-- Equivalent simulation statement with an actual shared Boolean circuit
for each successful batch. -/
theorem polynomial_iff_simulation :
    PolynomialDistortion ↔ ∃ D : ℕ → ℕ, PolynomiallyBounded D ∧
      ∀ (n : ℕ) (f : BooleanFunction n) N c, Produces {f} N c →
        ∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧
          N * C.size ≤ D n * c := by
  constructor
  · rintro ⟨D, hd, h⟩
    refine ⟨D, hd, fun n f N c hc => ?_⟩
    obtain ⟨C, hC, he⟩ := exists_computes_size_eq_complexity
      (I := interpretation) (f := single f)
    exact ⟨C, hC, by rw [he]; exact (singleton_factor_iff_runs f).mp (h n f) N c hc⟩
  · rintro ⟨D, hd, h⟩
    refine ⟨D, hd, fun n f => (singleton_factor_iff_runs f).mpr (fun N c hc => ?_)⟩
    obtain ⟨C, hC, hu⟩ := h n f N c hc
    exact (Nat.mul_le_mul_left _ (complexity_le_of_computes C hC)).trans hu

/-- A failure of polynomial distortion is equivalent to superpolynomial
savings by finite executions at arbitrarily large input lengths. -/
theorem not_polynomial_iff_savings :
    ¬ PolynomialDistortion ↔ ∀ e m : ℕ, ∃ n ≥ m, ∃ (f : BooleanFunction n) (N c : ℕ),
      0 < N ∧ Produces {f} N c ∧ n^e * c < N * complexity interpretation (single f) := by
  rw [polynomial_iff_eventual]
  push Not
  simp only [no_factor_iff_saving, ← singleton_cost_one, batchCost_one]

/-- A common size schedule can be fixed before the exponent and target.
Only the factor being tested changes the size at a given arity. -/
theorem polynomial_one_size :
    ∃ L : ℕ → ℕ, PolynomialDistortion ↔
      ∃ e m : ℕ, ∀ n ≥ m, ∀ f : BooleanFunction n,
        (n^e * L n + 1) * complexity interpretation (single f) ≤
          n^e * batchCost {f} (n^e * L n + 1) := by
  choose L h using one_size_test
  exact ⟨L, by simp only [polynomial_iff_eventual, h]⟩

end QGCT.Batch
