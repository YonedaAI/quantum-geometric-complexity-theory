module

public import QGCT.Masking.PriceGap
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Translated samples of order little-o of width over log width

The coefficient count is the requested sample order. Dividing the
width by one more than this count gives the largest available word
length. We prove the precise asymptotic growth needed to hide a
truth table of superpolynomial length in those words.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Batch Filter Asymptotics
open Cslib.Circuits.Boolean (interpretation)

theorem growth_iff_log (N m : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    (∀ d : ℕ, ∀ᶠ j in atTop, N j ^ d < 2 ^ m j) ↔
    ∀ d : ℕ, ∀ᶠ j in atTop, (Nat.log 2 (N j) + 1) * d ≤ m j := by
  constructor
  · intro hg d
    filter_upwards [hg (2 * d), hN.eventually (eventually_ge_atTop 2)] with j hj hn
    have hp : 1 ≤ Nat.log 2 (N j) :=
      Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    have h : 2 ^ ((Nat.log 2 (N j) + 1) * d) < 2 ^ m j := by
      calc
        _ ≤ 2 ^ (Nat.log 2 (N j) * (2*d)) := by
          apply Nat.pow_le_pow_right (by decide)
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ N j ^ (2*d) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
        _ < _ := hj
    exact ((pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp h).le
  · intro hlog d
    filter_upwards [hlog (d+1)] with j hj
    calc
      _ ≤ (2 ^ (Nat.log 2 (N j) + 1)) ^ d :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
      _ < 2 ^ m j := by
        rw [← pow_mul]
        apply Nat.pow_lt_pow_right (by decide)
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d)
          (Nat.succ_pos _)) hj

theorem logarithmic_fit_of_littleO (k : ℕ → ℕ)
    (hk : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n)) (d : ℕ) :
    ∀ᶠ n in atTop, (Nat.log 2 n + 1) * d * (k n + 1) ≤ n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := Real.log 2 / (4 * ((d : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hc
  filter_upwards [hk.bound hc,hlog,eventually_ge_atTop 2] with n h1 h2 hn
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hx
  have h1' : (k n : ℝ) * Real.log n ≤ c*n := by
    have hs : (k n : ℝ) ≤ c*((n : ℝ)/Real.log n) := by
      simpa only [Real.norm_natCast,Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
        using h1
    rw [← mul_div_assoc] at hs
    exact (le_div_iff₀ hp).mp hs
  have h2' : Real.log n ≤ c*n := by
    simpa [Function.comp_def,Real.norm_of_nonneg hp.le] using h2
  have hh : ((Nat.log 2 n : ℝ)+1)*Real.log 2 ≤ 2*Real.log n := by
    have he : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      simpa [Real.logb] using Real.natLog_le_logb n 2
    have hu := (le_div_iff₀ hl).mp he
    have hm := Real.log_le_log (by norm_num : (0 : ℝ)<2) (by exact_mod_cast hn : (2 : ℝ) ≤ n)
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ ((Nat.log 2 n : ℝ)+1)*(d+1)*(k n+1)*Real.log 2 := by gcongr; linarith
    _ = (((Nat.log 2 n : ℝ)+1)*Real.log 2)*(d+1)*(k n+1) := by ring
    _ ≤ 2*Real.log n * (d+1)*(k n+1) := by gcongr
    _ = (2*((d : ℝ)+1)) * ((k n : ℝ)*Real.log n + Real.log n) := by ring
    _ ≤ (2*((d : ℝ)+1))*(c*n+c*n) := by gcongr
    _ = (n : ℝ)*Real.log 2 := by unfold c; field_simp; ring

/-- Exact feasibility of the superpolynomial table condition for this
word layout, with arbitrary extra padding allowed. -/
theorem littleO_iff_fits (k : ℕ → ℕ) :
    ((fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n)) ↔
      ∃ m : ℕ → ℕ, (∀ n, k n * m n + m n ≤ n) ∧
        ∀ d : ℕ, ∀ᶠ n in atTop, n ^ d < 2 ^ m n := by
  constructor
  · intro hk
    let m (n : ℕ) := n / (k n + 1)
    refine ⟨m,fun n => ?_, (growth_iff_log id m tendsto_id).mpr ?_⟩
    · simpa [m,Nat.add_mul] using Nat.mul_div_le n (k n + 1)
    intro d
    filter_upwards [logarithmic_fit_of_littleO k hk d] with n hn
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hn
  rintro ⟨m,hfit,hg⟩
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨d,hd⟩ := exists_nat_gt (Real.log 2 / c)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdpos : 0 < (d : ℝ) := (div_pos hl hc).trans hd
  filter_upwards [hg d, eventually_ge_atTop 2] with n hn h2
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := Real.log_pos hx
  have hpow : (n : ℝ)^d < (2 : ℝ)^m n := by exact_mod_cast hn
  have hh := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hh
  have hkm : (k n : ℝ) * m n ≤ n := by
    exact_mod_cast (Nat.le_add_right _ _).trans (hfit n)
  simp only [Real.norm_natCast,Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le),
    ← mul_div_assoc, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hdpos
  calc
    _ = (k n : ℝ) * (d * Real.log n) := by ring
    _ ≤ (k n : ℝ) * ((m n : ℝ) * Real.log 2) := by gcongr
    _ = ((k n : ℝ) * (m n : ℝ)) * Real.log 2 := by ring
    _ ≤ (n : ℝ) * ((d : ℝ) * c) :=
      mul_le_mul hkm ((div_lt_iff₀ hc).mp hd).le hl.le (Nat.cast_nonneg _)
    _ = (d : ℝ) * (c * n) := by ring

/-- Every subcritical order admits a separation at every input width,
with a single pair of families defeating all polynomial budgets. -/
theorem price_gap_of_littleO (k : ℕ → ℕ)
    (hk : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n)) :
    PriceGap id k := by
  obtain ⟨m,hfit,hg⟩ := (littleO_iff_fits k).mp hk
  exact price_gap_of_growth id m k tendsto_id hfit hg

theorem sample_gap_of_littleO (k : ℕ → ℕ)
    (hk : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n)) :
    ∃ f g : (n : ℕ) → BooleanFunction n,
      (∀ n, SampleAgreement (f n) (g n) (k n) ∧ Agreement (f n) (g n) (k n)) ∧
      PolynomiallyBounded (fun n => complexity interpretation (single (g n))) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ n in atTop,
        (s n : ℝ) < maximumPrice {f n} ∧ s n < complexity interpretation (single (f n)) := by
  obtain ⟨f,g,ha,he,hp⟩ := price_gap_of_littleO k hk
  obtain ⟨d,hd⟩ := easyBudget_poly
  refine ⟨f,g,fun n => ⟨ha n,(ha n).agreement⟩,⟨d,?_⟩,hp⟩
  filter_upwards [hd] with n hn
  exact (he n).trans hn

end QGCT.Masking
