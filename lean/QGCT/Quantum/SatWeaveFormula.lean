module

public import QGCT.Quantum.SatWeaveTransfer

/-!
# Near-cubic formula lower bounds on the exact SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Filter Real

lemma density_rescale {c : ℝ} (hc : 0 ≤ c) (hn : 2 ≤ n) (hnL : n ≤ L)
    (h : L ≤ 13000*n) :
    c / 13000^3 * (L:ℝ)^3 / log (L:ℝ)^4 ≤ c * (n:ℝ)^3 / log (n:ℝ)^4 := by
  have h₀ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₁ : (n:ℝ) ≤ L := by exact_mod_cast hnL
  have h₂ : (L:ℝ) ≤ 13000*n := by exact_mod_cast h
  have hm := log_pos h₀
  have hs := pow_le_pow_left₀ hm.le (log_le_log (by positivity) h₁) 4
  have hp : c / 13000^3 * (L:ℝ)^3 ≤ c * (n:ℝ)^3 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 3)
      (by positivity : 0 ≤ c / 13000^3)).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right hp ((pow_pos hm 4).le.trans hs)).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hm 4) hs)

/-- A transfer at constant density from the CSLib Frontier
Tal–Andreev theorem to the existing binary SAT language. -/
theorem sat_formula_cubic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (L : ℕ) in atTop,
      c * (L:ℝ)^3 / log (L:ℝ)^4 ≤ formulaSize (slice L) := by
  obtain ⟨c,hc,B,hB⟩ := formulaSize_andreev_div_ge_pow_three_div_log_pow_four
  refine ⟨c / 13000^3,by positivity,?_⟩
  filter_upwards [dense B] with L h
  obtain ⟨b,hb,hn,hnL,hu,e,hp,he⟩ := h
  have hi : L ≤ 13000 * extent b := hu.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact (density_rescale hc.le hn hnL hi).trans
    ((hB b hb).trans (Nat.cast_le.mpr (formula_monotone hp he)))

/-- Unfolding charges every primary occurrence. No absence of sharing
or liveness is required for this structural bound. -/
theorem sat_path_cubic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (L : ℕ) in atTop,
      ∀ C : Circuit signature L 1, ComputesSAT C →
      c * (L:ℝ)^3 / log (L:ℝ)^4 ≤ cost C id ∅ (C.outputs 0) := by
  obtain ⟨c,hc,h⟩ := sat_formula_cubic
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL C he
  have hp : Projection (id : BitString L → BitString L) :=
    fun i => .inr ⟨i,fun _ => rfl⟩
  obtain ⟨F,hF,hf⟩ := segment hp (A:=univ) (w:=C.outputs 0) (R:=∅) (C:=C) (by simp)
  have hs : F.Computes interpretation (slice L) := by
    intro x
    rw [hf x (mem_univ _)]
    change C.eval interpretation x 0 = _
    rw [he,single_apply]
  exact hL.trans (Nat.cast_le.mpr ((formulaSize_le hs).trans hF))

end QGCT.Quantum.SatWeave
