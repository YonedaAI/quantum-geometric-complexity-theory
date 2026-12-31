module

public import QGCT.Entropy.TypesFiber
public import QGCT.Entropy.TypesLimit

/-!
# Balanced approximation of Shannon entropy

The common permutation source is independent of the chosen reading.
Theorem `balanced` gives exact equal-size fibers. Theorem `tendsto_log_card`
gives the limiting normalized binary logarithm of the number of words,
with no full-support assumption on the reading.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open scoped Classical BigOperators
open Filter Topology Finset
open Real (log logb)

variable {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]

theorem log_type_count (k : ℕ) (X : Ω → β) :
    log (Fintype.card (Set.range (word k X))) =
      log (k * Fintype.card Ω).factorial - ∑ y, log (k * count X y).factorial := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) (type_count k X)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have h₁ : (Fintype.card (Set.range (word k X)) : ℝ) ≠ 0 := by
    have : Nonempty (Set.range (word k X)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  have h₂ (y : β) (_ : y ∈ univ) : ((k * count X y).factorial : ℝ) ≠ 0 := by positivity
  rw [Real.log_mul h₁ (Finset.prod_ne_zero_iff.mpr h₂), Real.log_prod h₂] at h
  exact eq_sub_of_add_eq h

theorem centered_type_count (k : ℕ) (X : Ω → β) :
    log (Fintype.card (Set.range (word k X))) / k =
      centered (Fintype.card Ω) k - ∑ y, centered (count X y) k := by
  simp only [centered, log_type_count, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Nat.cast_sum, sum_count]
  ring

variable [Nonempty Ω]

omit [DecidableEq Ω] in
theorem entropy_formula (X : Ω → β) :
    entropy X =
      ((Fintype.card Ω : ℝ) * log (Fintype.card Ω) - ∑ y, (count X y : ℝ) * log (count X y)) /
        (Fintype.card Ω * log 2) := by
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (y : β) : mass X y * logb 2 (mass X y) =
      ((count X y : ℝ) * log (count X y) - (count X y : ℝ) * log (Fintype.card Ω)) /
        (Fintype.card Ω * log 2) := by
    by_cases hy : count X y = 0
    · simp [mass, hy]
    · rw [mass, Real.logb, Real.log_div (by exact_mod_cast hy) hΩ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  simp only [entropy, shannon, h, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_count]
  ring

/-- Normalized projected log-cardinalities converge to uniform-source
Shannon entropy. Every finite-valued reading shares the same sources and
the same normalization. -/
theorem tendsto_log_card (X : Ω → β) :
    Tendsto (fun k : ℕ => Real.logb 2 (Fintype.card (Set.range (word k X))) /
      ((k : ℝ) * Fintype.card Ω)) atTop (𝓝 (entropy X)) := by
  have hs := tendsto_finsetSum (f := fun y => centered (count X y)) univ
    (fun y _ => tendsto_centered (count X y))
  have he := ((tendsto_centered (Fintype.card Ω)).sub hs).div_const
    ((Fintype.card Ω : ℝ) * log 2)
  rw [entropy_formula]
  apply he.congr'
  filter_upwards with k
  rw [← centered_type_count, Real.logb]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QGCT.Entropy.Types
