module

public import QGCT.Uniform.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Essential norm equals the tail oscillation

Compact perturbations cannot suppress a discrepancy seen at infinitely
many distinct coordinates. Truncating finitely many rows proves the
reverse inequality. Everything is on the original infinite Hilbert space.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Metric

namespace QGCT.Uniform

def compactSet : Set Operator := {T | IsCompactOperator T}

theorem zero_compact : (0 : Operator) ∈ compactSet := isCompactOperator_zero

def essential (T : Operator) : ℝ := infDist T compactSet

theorem essential_nonneg (T : Operator) : 0 ≤ essential T := infDist_nonneg

theorem essential_le_norm (T : Operator) : essential T ≤ ‖T‖ := by
  simpa [essential] using (infDist_le_dist_of_mem (x := T) zero_compact)

theorem compact_iff (T : Operator) : IsCompactOperator T ↔ essential T = 0 :=
  (show IsClosed compactSet from isClosed_setOfPred_isCompactOperator).mem_iff_infDist_zero
    ⟨_,zero_compact⟩

namespace Reading

variable (f : Reading) (e : Pairs) {a : ℝ}

def gap (x : Word) := |f.value (swap e x) - f.value x|

theorem gap_bound (K : Operator) {ε : ℝ} (hε : 0 < ε) (hk : IsCompactOperator K) :
    ∀ᶠ x in cofinite, f.gap e x < ‖f.commutator e - K‖ + ε := by
  filter_upwards [compact_tail hk hε] with x hx
  let v : Hilbert := lp.single 2 (swap e x) 1
  have hv : ‖v‖ = 1 := by rw [lp.norm_single (by norm_num),norm_one]
  have he : f.gap e x = ‖f.commutator e v x‖ := by
    rw [f.at_word, show v (swap e x) = 1 from lp.single_apply_self _ _ _,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    rfl
  have hb : ‖f.commutator e v x - K v x‖ ≤ ‖f.commutator e - K‖ := by
    have hi := (f.commutator e - K).le_opNorm v
    rw [hv,mul_one] at hi
    exact (lp.norm_apply_le_norm (by norm_num) ((f.commutator e - K) v) x).trans hi
  rw [he]
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ _) (add_lt_add_of_le_of_lt hb (hx v hv.le))

theorem gap_of_essential_lt (h : essential (f.commutator e) < a) :
    ∀ᶠ x in cofinite, f.gap e x < a := by
  obtain ⟨K,hk,hK⟩ := (infDist_lt_iff ⟨_,zero_compact⟩).mp h
  rw [dist_eq_norm] at hK
  simpa using f.gap_bound e K (sub_pos.mpr hK) hk

theorem essential_le (ha : 0 ≤ a) (h : ∀ᶠ x in cofinite, f.gap e x ≤ a) :
    essential (f.commutator e) ≤ a := by
  classical
  let S := {x | ¬ f.gap e x ≤ a}
  let K := (detect S).observable.comp (f.commutator e)
  have hk : K ∈ compactSet := by
    apply finite_rows_compact
    filter_upwards [h] with x hx
    intro v
    simp [K,detect_value,S,hx]
  apply (infDist_le_dist_of_mem hk).trans
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  rw [← exchange_norm e v, ← Real.norm_of_nonneg ha, ← norm_smul]
  refine lp.norm_mono (by norm_num) fun x => ?_
  have he : (f.commutator e - K) v x =
      f.commutator e v x - ((detect S).value x:ℂ) * f.commutator e v x := rfl
  rw [he,detect_value]
  by_cases hx : x ∈ S
  · simp [hx]; positivity
  simp only [hx,↓reduceIte,Complex.ofReal_zero,zero_mul,sub_zero,f.at_word,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  have hxa : f.gap e x ≤ a := of_not_not hx
  change _ ≤ ‖a • exchange e v x‖
  rw [norm_smul,Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right hxa (norm_nonneg _)

theorem essential_le_of_pairs (ha : 0 ≤ a)
    (h : ∀ᶠ n in atTop, |f.value (e (n,false)) - f.value (e (n,true))| ≤ a) :
    essential (f.commutator e) ≤ a := by
  refine f.essential_le e ha (outside_finite e (fun x hx => by simpa [gap,hx]) ?_)
  filter_upwards [h] with n hn
  intro b
  rw [gap,swap_apply]
  cases b
  · simpa [abs_sub_comm] using hn
  exact hn

theorem pairs_of_essential_lt (h : essential (f.commutator e) < a) :
    ∀ᶠ n in atTop, |f.value (e (n,false)) - f.value (e (n,true))| < a := by
  filter_upwards [(port_infinity e true).eventually (f.gap_of_essential_lt e h)] with n hn
  simpa [gap] using hn

end Reading
end QGCT.Uniform
