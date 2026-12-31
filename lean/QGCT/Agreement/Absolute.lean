module

public import QGCT.Agreement.Fourth

/-!
# An absolute first moment from the quadratic and quartic bounds
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

variable {e : I → BitString n}

theorem quartic (a t : ℝ) (ht : 0 ≤ t) :
    3*t^2*a^2 ≤ 2*t^3*|a| + a^4 := by
  have hu : 0 ≤ |a| * (|a|-t)^2 * (|a|+2*t) := by positivity
  have hh : |a|^4 = a^4 := by rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]
  linarith only [show 0 ≤ |a|^4 - 3*t^2*|a|^2 + 2*t^3*|a| from
    hu.trans_eq (by ring),congrArg (fun x => 3*t^2*x) (sq_abs a),hh]

def absolute (e : I → BitString n) (v : I → ℝ) := ∑ w, |reading e v w|

theorem absolute_nonneg (v : I → ℝ) : 0 ≤ absolute e v := sum_nonneg fun _ _ => abs_nonneg _

theorem average_lower (he : PairCode e) (v : I → ℝ) :
    (Fintype.card (BitString n):ℝ)^2 * energy v ≤ 3 * absolute e v ^ 2 := by
  let K := (Fintype.card (BitString n):ℝ)
  have hK : 0 < K := mass_pos n
  have hQ : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  rcases hQ.eq_or_lt with h|h
  · rw [← h,mul_zero]
    positivity
  let t := Real.sqrt (3 * energy v)
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t^2 = 3 * energy v := Real.sq_sqrt (by positivity)
  have hs := sum_le_sum (s := univ) (fun w _ => quartic (reading e v w) t ht.le)
  rw [← mul_sum,sum_add_distrib,← mul_sum,second he.inj] at hs
  have hb : 3*t^2*(K * energy v) ≤ 2*t^3*absolute e v + K*(3*energy v ^ 2) :=
    hs.trans (add_le_add le_rfl (fourth he v))
  rw [pow_succ t 2,ht₂] at hb
  have hl : K * energy v ≤ t * absolute e v := by
    apply le_of_mul_le_mul_left _ h
    linarith
  have hs' := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,mul_pow,ht₂] at hs'
  apply le_of_mul_le_mul_left _ h
  change energy v * (K^2 * energy v) ≤ _
  linarith
end QGCT.Agreement
