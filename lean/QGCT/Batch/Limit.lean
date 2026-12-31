module

public import QGCT.Batch.Reserve
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic exchange cost

The infimum over positive batch sizes equals the limit of the entire
sequence of average costs. Both are the exact rational dual optimum,
whether or not a reserve-free finite batch attains that optimum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open Filter Topology

variable {α : Type*} {R : Rules α} {s t : α} {p : α → ℚ}

def averageCost (R : Rules α) (s t : α) (N : ℕ) : ℝ := (cost R s t N : ℝ) / N

def rate (R : Rules α) (s t : α) : ℝ := ⨅ N : ℕ, averageCost R s t (N + 1)

theorem averageCost_nonneg (R : Rules α) (s t : α) (N : ℕ) : 0 ≤ averageCost R s t N := by
  unfold averageCost
  positivity

theorem rate_le (R : Rules α) (s t : α) (N : ℕ) :
    rate R s t ≤ averageCost R s t (N + 1) :=
  ciInf_le (f := fun n => averageCost R s t (n+1))
    ⟨0, by rintro _ ⟨n, rfl⟩; exact averageCost_nonneg _ _ _ _⟩ N

theorem feasible_average_le (h : Access R s) (hp : Feasible R p) (t : α)
    {N : ℕ} (hn : 0 < N) : ((p t - p s : ℚ) : ℝ) ≤ averageCost R s t N := by
  apply (le_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hn)).mpr
  rw [mul_comm]
  exact_mod_cast cost_lower h hp t N

theorem feasible_rate_le (h : Access R s) (hp : Feasible R p) (t : α) :
    ((p t - p s : ℚ) : ℝ) ≤ rate R s t :=
  le_ciInf fun _ => feasible_average_le h hp t (Nat.succ_pos _)

theorem Optimal.average_tendsto (ho : Optimal R s t p) (h : Access R s) :
    Tendsto (averageCost R s t) atTop (𝓝 ((p t - p s : ℚ) : ℝ)) := by
  obtain ⟨C, hc⟩ := ho.bounded_overhead h
  have ht : Tendsto (fun N : ℕ => ((p t - p s : ℚ) : ℝ) + C / (N : ℝ)) atTop
      (𝓝 ((p t - p s : ℚ) : ℝ)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (C : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_add
        ((p t - p s : ℚ) : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact (eventually_gt_atTop 0).mono fun _ hn => feasible_average_le h ho.feasible t hn
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm _ (N : ℝ)]
    exact_mod_cast hc N

theorem Optimal.rate_eq (ho : Optimal R s t p) (h : Access R s) :
    rate R s t = ((p t - p s : ℚ) : ℝ) := by
  apply le_antisymm _ (feasible_rate_le h ho.feasible t)
  exact ge_of_tendsto' ((ho.average_tendsto h).comp (tendsto_add_atTop_nat 1)) (rate_le _ _ _)

/-- Finite exchange systems have a rational limiting average cost, with
a matching optimal price and uniformly bounded additive overhead. -/
theorem finite_rate [Finite α] (h : Access R s) (t : α) :
    ∃ p, Optimal R s t p ∧ rate R s t = ((p t - p s : ℚ) : ℝ) ∧
      Tendsto (averageCost R s t) atTop (𝓝 (rate R s t)) ∧
      ∃ C : ℕ, ∀ N : ℕ, (cost R s t N : ℚ) ≤ N * (p t - p s) + C := by
  obtain ⟨p, hp⟩ := optimal_exists R s t (h.prepare t)
  exact ⟨p, hp, hp.rate_eq h, by rw [hp.rate_eq h]; exact hp.average_tendsto h,
    hp.bounded_overhead h⟩

end QGCT.Batch
