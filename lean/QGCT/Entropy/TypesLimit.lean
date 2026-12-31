module

public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# A centered factorial limit

The same centering works simultaneously for the total count and for
every histogram entry, including zero. Subtracting the centered terms
will cancel the common linear drift exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open Filter Topology
open Real (log)

def centered (a k : ℕ) : ℝ :=
  (log (k * a).factorial - (a : ℝ) * (k * (log k - 1))) / k

theorem centered_eq {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    centered a k =
      (log (Stirling.stirlingSeq (k * a)) + 1/2 * log (2 * a)) / k +
      1/2 * (log k / k) + a * log a := by
  have h := Stirling.log_stirlingSeq_formula (k * a)
  rw [Nat.cast_mul, Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (x := (k : ℝ)) (y := a) (by positivity) (by positivity),
    show (2 : ℝ) * (k * a) = k * (2 * a) by ring,
    Real.log_mul (x := (k : ℝ)) (by positivity) (by positivity)] at h
  rw [centered, h]
  field_simp
  ring

theorem tendsto_centered (a : ℕ) :
    Tendsto (centered a) atTop (𝓝 ((a : ℝ) * log a)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hz : centered 0 = fun _ => 0 := by funext k; simp [centered]
    rw [hz, Nat.cast_zero, zero_mul]
    exact tendsto_const_nhds
  obtain ⟨u, hu, ht⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have hs : Tendsto (fun k : ℕ => log (Stirling.stirlingSeq (k * a))) atTop (𝓝 (log u)) :=
    (ht.comp (tendsto_id.atTop_mul_const' ha)).log hu.ne'
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => log k / k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have h₁ := (hs.add_const (1/2 * log (2 * a))).div_atTop hn
  have h₂ := (h₁.add (hl.const_mul (1/2))).add_const ((a : ℝ) * log a)
  simp only [mul_zero, add_zero, zero_add] at h₂
  exact h₂.congr' ((eventually_gt_atTop 0).mono (fun _ hk => (centered_eq ha hk).symm))

end QGCT.Entropy.Types
