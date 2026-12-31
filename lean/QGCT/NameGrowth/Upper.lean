module

public import QGCT.NameGrowth.Base
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A sharp square-root correction for the variable-set upper bound

There are exactly 2^j names with j+1 binary digits. Keeping this factor
and the charge per name in the exponential moment determines the leading
constant in the sublinear correction. Zero is counted separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical

namespace QGCT.NameGrowth

/-- The elementary integral upper bound for the logarithm of a factorial,
obtained by telescoping the one-step concavity inequality for the logarithm. -/
theorem log_factorial_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    have hv : 0 < (m:ℝ)+1 := by positivity
    have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hl := log_le_sub_one_of_pos (div_pos hp hv)
    rw [log_div hp.ne' hv.ne'] at hl
    have hh := mul_le_mul_of_nonneg_right hl hv.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hv.ne'] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul hv.ne' hf.ne']
    linarith only [ih,hh]

/-- Logarithmic lower bound obtained from the count with the two
successive factorials. No positive lower bound on m is needed. -/
theorem log_product {m r x y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y)
    (h : r^m * 2^x ≤ 2 * m.factorial * (m+1).factorial * y) :
    ((m:ℝ)+1) * Real.log r + (x:ℝ)*Real.log 2 -
      (2*((m:ℝ)+1)*Real.log ((m:ℝ)+1) - 2*((m:ℝ)+1) +
        Real.log r + Real.log ((m:ℝ)+1) + 2 + Real.log 2) ≤ Real.log y := by
  have hc : (r:ℝ)^m * 2^x ≤ 2 * (m.factorial:ℝ) * (m+1).factorial * y := by
    exact_mod_cast h
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq : 0 < (y:ℝ) := by exact_mod_cast hy
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hg : 0 < ((m+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (m+1)
  have hl := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) hq.ne',log_mul (by positivity) hg.ne',
    log_mul (by norm_num) hf.ne'] at hl
  have hs := log_factorial_bound (m+1) (by omega)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) hf.ne'] at hs hl
  linarith only [hs,hl]

private def weight (c : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  exp (-(log 2/8 + t) * (8*i.size + c))

private theorem shell_coefficient (c : ℕ) :
    8 * scale c ^ 2 = exp (-(log 2/8)*c - log 2) := by
  rw [scale,div_pow,pow_two,←exp_add,exp_sub,exp_log (by norm_num)]
  ring_nf

private theorem shell (c j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Ico (2^j) (2^(j+1)), weight c t i ≤
      8 * scale c ^ 2 * exp (-(8*t) * ((j:ℝ)+1)) := by
  have hsize (i : ℕ) (hi : i ∈ Ico (2^j) (2^(j+1))) : i.size = j+1 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact le_antisymm (Nat.size_le.mpr hu) (Nat.lt_size.mpr hl)
  have hcard : (Ico (2^j) (2^(j+1)) : Finset ℕ).card = 2^j := by
    rw [Nat.card_Ico,pow_succ]
    omega
  have he : ((2^j:ℕ):ℝ) = exp ((j:ℝ)*log 2) := by
    rw [exp_natCast_mul,exp_log (by norm_num)]
    norm_cast
  calc
    _ = ∑ _i ∈ (Ico (2^j) (2^(j+1)) : Finset ℕ),
        exp (-(log 2/8 + t) * (8*((j:ℝ)+1) + c)) := by
      exact sum_congr rfl fun i hi => by rw [weight,hsize i hi,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,hcard,he,←exp_add,shell_coefficient,←exp_add,exp_le_exp]
      linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) c)]

private theorem weight_sum (c L : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ i ∈ range (2^L), weight c t i) ≤ 1 + scale c ^ 2 / t := by
  have hs : (∑ i ∈ range (2^L), weight c t i) ≤
      1 + 8 * scale c ^ 2 * ∑ j ∈ range L, exp (-(8*t)*((j:ℝ)+1)) := by
    induction L with
    | zero =>
      simp only [pow_zero,sum_range_one,range_zero,sum_empty,mul_zero,add_zero,
        weight,Nat.size_zero,Nat.cast_zero,zero_add,exp_le_one_iff]
      have hl : 0 < log 2 := log_pos (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    | succ L ih =>
      have hpow : (2:ℕ)^L ≤ 2^(L+1) := by rw [pow_succ]; omega
      rw [←sum_range_add_sum_Ico _ hpow,sum_range_succ,mul_add,←add_assoc]
      exact add_le_add ih (shell c L ht)
  have hg := QGCT.Quantum.SatEntropy.geometric (show 0 < 8*t by positivity) (L+1)
  rw [sum_range_succ'] at hg
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,exp_zero] at hg
  have hgeom : (∑ j ∈ range L, exp (-(8*t)*((j:ℝ)+1))) ≤ 1/(8*t) := by linarith only [hg]
  refine hs.trans (add_le_add_right ?_ _)
  apply (mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 8 * scale c ^ 2 by positivity)).trans_eq
  field_simp

private theorem partition (c L : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ S ∈ (range (2^L)).powerset, ∏ i ∈ S, weight c t i) ≤ exp (1 + scale c ^ 2 / t) := by
  rw [←prod_add_one]
  refine le_trans ?_ (exp_le_exp.mpr (weight_sum c L ht))
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by unfold weight; positivity) (fun _ _ => add_one_le_exp _)

private theorem weight_product (c : ℕ) (t : ℝ) (S : Finset ℕ) :
    (∏ i ∈ S, weight c t i) = exp (-(log 2/8 + t) * cost c S) := by
  rw [cost,Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
  simp only [weight,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

/-- A finite exponential-moment inequality at any positive tilt. -/
theorem moment_bound (c L : ℕ) {t : ℝ} (ht : 0 < t) :
    log (number c L) ≤ (log 2/8 + t) * L + 1 + scale c ^ 2 / t := by
  have hsub : family c L ⊆ (range (2^L)).powerset := filter_subset _ _
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hm : (number c L:ℝ) * exp (-(log 2/8 + t) * L) ≤ exp (1 + scale c ^ 2 / t) := by
    refine le_trans ?_ (partition c L ht)
    rw [number,←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ?_))
    · refine sum_le_sum fun S hs => ?_
      rw [weight_product,exp_le_exp]
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_family.mp hs)) (by linarith)
    exact prod_nonneg fun _ _ => (exp_pos _).le
  have hn : 0 < (number c L:ℝ) := by exact_mod_cast number_pos c L
  have he := log_le_log (mul_pos hn (exp_pos _)) hm
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp,log_exp] at he
  linarith only [he]

/-- Optimize the linear and reciprocal terms at scale c divided by √L. -/
theorem upper (c L : ℕ) (hL : 0 < L) :
    Real.log (number c L) ≤ Real.log 2 * L / 8 + 2 * scale c * Real.sqrt L + 1 := by
  have hs := scale_pos c
  have hr : 0 < Real.sqrt L := by positivity
  refine (moment_bound c L (div_pos hs hr)).trans_eq ?_
  have h₁ : scale c ^ 2 / (scale c / Real.sqrt L) = scale c * Real.sqrt L := by field_simp
  have h₂ : scale c / Real.sqrt L * L = scale c * Real.sqrt L := by
    rw [div_mul_eq_mul_div,div_eq_iff hr.ne',mul_assoc,Real.mul_self_sqrt (by positivity)]
  rw [h₁,add_mul,h₂]
  ring

end QGCT.NameGrowth
