module

public import QGCT.Quantum.SatTraceBarrier
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy and the number of edges split at one observation
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Real

lemma pow_balance (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q = 1) (k : ℕ) :
    2*(1/2:ℝ)^k ≤ p^k+q^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have he : 0 ≤ (p-q)*(p^k-q^k) := by
      rcases le_total p q with ht|ht
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
          (sub_nonpos.mpr (pow_le_pow_left₀ hp ht _))
      exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (pow_le_pow_left₀ hq ht _))
    rw [pow_succ,pow_succ,pow_succ]
    nlinarith only [ih,he,congrArg (fun x => x*(p^k+q^k)) h]

/-- Bernoulli entropy in bits dominates four times the variance.
After dividing by p(1-p), each term of the logarithm series is smallest
at the fair split. -/
lemma variance_le_entropy {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    4*p*(1-p)*log 2 ≤ binEntropy p := by
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz];simp
  rcases hp'.eq_or_lt with hz|hp'
  · rw [hz];simp
  have hs : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)/(n+1)) (log 2) := by
    have h := hasSum_pow_div_log_of_abs_lt_one (x:=1/2) (by norm_num)
    rwa [show (1-(1/2):ℝ) = 2⁻¹ by norm_num,log_inv,neg_neg] at h
  have h₁ := (hasSum_pow_div_log_of_abs_lt_one
    (show |p| < 1 by rw [abs_of_pos hp];exact hp')).mul_left (1-p)
  have h₂ := (hasSum_pow_div_log_of_abs_lt_one
    (show |1-p| < 1 by rw [abs_of_pos (by linarith)];linarith)).mul_left p
  rw [sub_sub_cancel] at h₂
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  simp only [neg_mul,← mul_neg]
  refine hasSum_le (fun i => ?_) (hs.mul_left (4*p*(1-p))) (h₂.add h₁)
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [pow_succ,pow_succ,pow_succ]
  have h := mul_le_mul_of_nonneg_left (pow_balance p (1-p) hp.le (by linarith)
    (by ring) i) (show 0 ≤ p*(1-p) by nlinarith)
  linarith only [h]

def splitInfo (a b : ℕ) : ℝ :=
  ((a+b : ℕ):ℝ) * binEntropy ((a:ℝ)/(a+b:ℕ)) / log 2

lemma split_nonneg (a b : ℕ) : 0 ≤ splitInfo a b := by
  have h : (a:ℝ)/(a+b:ℕ) ≤ 1 := by
    by_cases he : a+b = 0
    · simp [he]
    exact (div_le_one (by positivity)).mpr (by push_cast;linarith)
  exact div_nonneg (mul_nonneg (by positivity) (binEntropy_nonneg (by positivity) h))
    (log_nonneg (by norm_num))

lemma split_le (a b : ℕ) : splitInfo a b ≤ ((a+b:ℕ):ℝ) := by
  rw [splitInfo,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (by positivity)

lemma split_ge (a b : ℕ) :
    4*(a:ℝ)*b ≤ ((a+b:ℕ):ℝ) * splitInfo a b := by
  by_cases hs : a+b = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hs
    simp
  have hp : (0:ℝ) < (a+b:ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero hs)
  have he := variance_le_entropy (p:=(a:ℝ)/(a+b:ℕ)) (by positivity)
    ((div_le_one hp).mpr (by push_cast;linarith))
  rw [splitInfo,← mul_div_assoc,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg ((a+b:ℕ):ℝ))
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  field_simp
  push_cast
  ring

end QGCT.Quantum.SatFlow
