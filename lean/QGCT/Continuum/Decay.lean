module

public import QGCT.Continuum.Logistic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The normalized transverse intensity has a universal interior limit
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

theorem pointwise_zero (t : Site) :
    Tendsto (fun n => x n t) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/((n:ℝ)+4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun n => x_nonneg n t) (fun n => ?_) h
  exact (le_div_iff₀' (by positivity : (0:ℝ) < n+4)).mpr (x_bound n t)

theorem x_pos {t : Site} (h : mix t ≠ 0) (n : ℕ) : 0 < x n t := by
  induction n with
  | zero => rw [start_sq]; exact sq_pos_of_ne_zero h
  | succ n ih =>
    rw [logistic]
    have hh : x n t ≤ x 0 t := x_falls t (Nat.zero_le n)
    exact mul_pos ih (by linarith [initial_bound t])

theorem time_change {t : Site} (h : mix t ≠ 0) (n : ℕ) :
    (x n t)⁻¹ = (x 0 t)⁻¹ + ∑ j ∈ range n, (1-x j t)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : x n t ≤ x 0 t := x_falls t (Nat.zero_le n)
    have hp : 0 < 1-x n t := by linarith [initial_bound t]
    have hq := x_pos h n
    rw [logistic,sum_range_succ,← add_assoc,← ih]
    field_simp
    ring

theorem universal {t : Site} (h : mix t ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)*x n t) atTop (𝓝 1) := by
  have hc : Tendsto (fun j => (1-x j t)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (pointwise_zero t)).inv₀ (by norm_num)
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin inv_steps).mul_const ((x 0 t)⁻¹)
  have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (x n t)⁻¹) atTop (𝓝 1) := by
    have hd := ht.add hc.cesaro
    rw [zero_mul,zero_add] at hd
    exact hd.congr fun n => by rw [time_change h n,mul_add]
  simpa [mul_comm] using hh.inv₀ one_ne_zero

theorem normalized_increases (t : Site) : Monotone (fun n : ℕ => (n:ℝ)*x n t) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp : 0 ≤ 1-((n:ℝ)+1)*x n t := by nlinarith [x_bound n t,x_nonneg n t]
  rw [logistic,Nat.cast_succ]
  nlinarith [mul_nonneg (x_nonneg n t) hp]

theorem normalized_le (n : ℕ) (t : Site) : (n:ℝ)*x n t ≤ 1 := by
  nlinarith [x_bound n t,x_nonneg n t]

end QGCT.Continuum
