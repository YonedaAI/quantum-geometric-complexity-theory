module

public import QGCT.Quantum.SatWeaveCubic

/-!
# Counting exceptional sets of expensive gates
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

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

open Real

lemma growth_bound {q t : ℕ} (h : 2*k ≤ t*2^q) :
    (1+((2:ℝ)^q)⁻¹)^k ≤ 2^t := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  have hi : 2*(k:ℝ) ≤ t*(2:ℝ)^q := by exact_mod_cast h
  have hu : (k:ℝ)*((2:ℝ)^q)⁻¹ ≤ t*(1/2:ℝ) := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+((2:ℝ)^q)⁻¹)
  rw [add_sub_cancel_left] at hl
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k:ℝ))).trans
    (hu.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)))

lemma sparse_count {q t : ℕ} (h : 2*k ≤ t*2^q) (D : Finset (Finset (Fin k)))
    (hd : ∀ u ∈ D, q*u.card ≤ t) : D.card ≤ 2^(2*t) := by
  let r := ((2:ℝ)^q)⁻¹
  have he : (∑ u ∈ (univ : Finset (Fin k)).powerset, r^u.card) = (1+r)^k := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_one_add (f:=fun _ => r) (univ : Finset (Fin k))).symm
  have h₀ : (∑ u ∈ D, r^u.card) ≤ (2:ℝ)^t := by
    refine (sum_le_sum_of_subset_of_nonneg
        (show D ⊆ (univ : Finset (Fin k)).powerset from fun _ _ => mem_powerset.mpr (subset_univ _))
        (fun _ _ _ => by unfold r;positivity)).trans ?_
    rw [he]
    exact growth_bound h
  have hu (u) (h : u ∈ D) : ((2:ℝ)^t)⁻¹ ≤ r^u.card := by
    unfold r
    rw [inv_pow,← pow_mul,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hd u h))
  have ht := (sum_le_sum hu).trans h₀
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add,← two_mul] at ht
  exact_mod_cast ht

end QGCT.Quantum.SatWeave
