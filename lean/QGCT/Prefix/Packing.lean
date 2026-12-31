module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Finite-dimensional packing at arbitrary margin
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Metric MeasureTheory
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] {δ R : ℝ}

theorem packing (x : I → E) (hδ : 0 < δ) (hR : 0 < R)
    (h : ∀ i, δ + ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → δ + δ ≤ ‖x i - x j‖) :
    (Fintype.card I : ℝ) ≤ (R / δ)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let B (i : I) := ball (x i) δ
  have disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact ball_disjoint_ball (by rw [dist_eq_norm]; exact hs i j hij)
  have incl : (⋃ i, B i) ⊆ ball 0 R := by
    exact Set.iUnion_subset fun i => ball_subset_ball' (by rw [dist_zero_right];exact h i)
  have vol (z : E) {r : ℝ} (hr : 0 < r) :
      μ.real (ball z r) = r^finrank ℝ E * μ.real (ball 0 1) := by
    simp only [measureReal_def,μ.addHaar_ball_of_pos z hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hpos : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hm := measureReal_mono (μ:=μ) incl measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype (f:=B) disj (fun _ => measurableSet_ball)
      (fun _ => measure_ball_lt_top.ne),vol _ hR] at hm
  simp only [B,vol _ hδ,sum_const,card_univ,nsmul_eq_mul,←mul_assoc] at hm
  rw [div_pow, le_div_iff₀ (pow_pos hδ _)]
  exact le_of_mul_le_mul_right hm hpos
end QGCT.Prefix
