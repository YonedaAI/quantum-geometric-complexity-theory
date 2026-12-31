module

public import QGCT.Quantum.SatConditionalPacked

/-!
# Predictions at the actual reused gates, with output excluded
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable [Fintype I] {f : Pins C → BitString n → ℝ}

omit [Fintype I] in
lemma expected_shared (hp : Projection e) (C : Circuit signature L 1)
    (θ : BitString n → I) (p : BitString n → ℝ) :
    expected C e (signals C) (signals C) θ p + debit C e (signals C) (C.outputs 0) ≤
      (reads C e : ℝ) := by
  have hd := expected_le hp (signals C) (signals C) θ p
  rw [signal_cost] at hd
  exact (add_le_add_left hd _).trans (by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (split_shared Subset.rfl))

/-- Causal prediction pays for previously unobserved information at
shared gates. The output is billed separately as a residual formula. -/
theorem shared_forecast (hw : Residual W θ (response C e)) (hp : Projection e)
    (hc : Causal C e (signals C) θ f) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - Real.sqrt (debit C e (signals C) (C.outputs 0))))^2 ≤
      expected C e (signals C) (signals C) θ p *
      min (fresh p (record C e (signals C)) θ) (risk C e (signals C) f p) ∧
    quotient W p ^ 2 ≤ reads C e *
      (min (fresh p (record C e (signals C)) θ) (risk C e (signals C) f p) + 1) := by
  have hk := keep_residual hw (record C e (signals C))
  have hr : Residual (keep W (record C e (signals C))) (record C e (signals C))
      (response C e) := ⟨hk.toCapacity,fun x y h => congrArg Prod.snd (hk.same x y h),hk.opposite⟩
  have hd := output_price hp hr p
  have hz := (scaled_witness hw.toCapacity p).forecast hp hc Subset.rfl
    (fun _ h he => (he h).elim)
  have he := decompose p (record C e (signals C)) hw.same
  constructor
  · exact (residual_subtract he (hd.trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)).symm)
      (Real.sqrt_nonneg _)).trans hz
  have hn := le_min (fresh_nonneg p (record C e (signals C)) θ)
    (risk_nonneg (C:=C) (e:=e) (P:=signals C) (f:=f) (p:=p))
  rw [he]
  exact (sq_add expected_nonneg (Nat.cast_nonneg _) hn zero_le_one hz
    (hd.trans_eq (mul_one _).symm)).trans
    (mul_le_mul_of_nonneg_right (expected_shared hp C θ p) (add_nonneg hn zero_le_one))

variable {r : ℕ}

theorem layout_forecast (π : Layout n k r) (hp : Projection e)
    (hg : response C e = parity n) (hc : Causal C e (signals C) (π.view false) f) :
    (2*(k:ℝ))^2 ≤ reads C e *
      (min (conditional (record C e (signals C)) (π.view false))
        (risk C e (signals C) f (fun _ => 1)) + 1) := by
  have hw : Residual (translated (π.view false) (π.mask false) (fun _ => 1))
      (π.view false) (response C e) := by rw [hg]; exact (π.packing false).residual _
  rw [← all_hidden π,retained_eq,← fresh_ones]
  exact (shared_forecast hw hp hc _).2


/-- Total number of incorrect next-gate forecasts along one evaluation. -/
def mistakes (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (g : Pins C → BitString n → Bool) (x : BitString n) :=
  (R.filter fun w => observe C e w x ≠ g w x).card

omit [Fintype I] in
lemma risk_bit (g : Pins C → BitString n → Bool) (p : BitString n → ℝ) :
    risk C e R (fun w x => spin (g w x)) p =
      (∑ x, p x ^ 2 * (4 * mistakes C e R g x)) / energy p univ := by
  unfold risk loss residual
  rw [sum_comm]
  refine congrArg (· / energy p univ) (sum_congr rfl fun x _ => ?_)
  rw [← mul_sum,mistakes,← nsmul_eq_mul' 4,← sum_const,sum_filter]
  refine congrArg (p x ^ 2 * ·) (sum_congr rfl fun w _ => ?_)
  cases observe C e w x <;> cases h : g w x <;> norm_num [spin,h]

/-- A predictor may use all previous shared values and the public
control. Even a different set of b errors per input still forces a
quadratic size price divided by 4b+1. -/
theorem mistakes_size (π : Layout n k r) (hp : Projection e)
    (hg : response C e = parity n) {g : Pins C → BitString n → Bool}
    (hc : Causal C e (signals C) (π.view false) (fun w x => spin (g w x)))
    {b : ℕ} (hb : ∀ x, mistakes C e (signals C) g x ≤ b) :
    (2*k)^2 ≤ (2*C.size+1)*(4*b+1) := by
  have hu := layout_forecast π hp hg hc
  have hr : risk C e (signals C) (fun w x => spin (g w x)) (fun _ => 1) ≤ 4*b := by
    rw [risk_bit]
    have hp : 0 < energy (fun _ => 1) (univ : Finset (BitString n)) := by
      simp [energy]
    rw [div_le_iff₀ hp,mul_comm,energy,sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb x)) (by norm_num)) (sq_nonneg _)
  have ht := hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ((min_le_right _ _).trans hr) _) (Nat.cast_nonneg _))
  exact (show (2*k)^2 ≤ reads C e * (4*b+1) by exact_mod_cast ht).trans
    (Nat.mul_le_mul_right _ (reads_bound _ _))

end QGCT.Quantum.SatConditional
