module

public import QGCT.Masking.Translation
public import QGCT.Moments.Alternative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# A single empirical probe for a translated sign tensor

A sample is an ordered list with possible repetitions. We average
over a common translation of all input rows, not independent translations
of the slots. This is an even moment of a signed correlation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib
open QGCT.Masking

namespace QGCT.Moments

variable {n m k B : ℕ}

theorem sign_self (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem sign_flip (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

theorem sign_score (a b : Bool) :
    sign a * sign b = 1 - 2*(if b ≠ a then 1 else 0) := by
  cases a <;> cases b <;> norm_num [sign]

theorem rows (n : ℕ) : Fintype.card (BitString n) = 2^n := by
  simp [BitString]

def correlation (f : BooleanFunction n) (z : Fin m → BitString n) (g : BooleanFunction n)
    (a : BitString n) : ℝ :=
  ∑ t, sign (f (z t)) * sign (g (shift a (z t)))

def response (k : ℕ) (f : BooleanFunction n) (z : Fin m → BitString n) (g : BooleanFunction n) :=
  ∑ a, (correlation f z g a)^(2*k)

/-- Contraction of a rank-one test with the unnormalized moment tensor. -/
theorem response_contraction (f : BooleanFunction n) (z : Fin m → BitString n)
    (g : BooleanFunction n) :
    response k f z g = ∑ x : Fin (2*k) → Fin m,
      (∏ i, sign (f (z (x i)))) * moment g (fun i => z (x i)) := by
  have h (a : BitString n) : (correlation f z g a)^(2*k) =
      ∑ x : Fin (2*k) → Fin m, (∏ i, sign (f (z (x i)))) *
        (∏ i, sign (g (shift a (z (x i))))) := by
    have he := Fintype.prod_sum (fun (_ : Fin (2*k)) (t : Fin m) =>
      sign (f (z t)) * sign (g (shift a (z t))))
    simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, correlation] using he
  simp only [response,h,moment,Finset.mul_sum]
  rw [sum_comm]

theorem response_eq {g g' : BooleanFunction n} (h : Agreement g g' (2*k))
    (f : BooleanFunction n) (z : Fin m → BitString n) : response k f z g = response k f z g' := by
  rw [response_contraction,response_contraction]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (h _ le_rfl _)

theorem response_nonneg (f : BooleanFunction n) (z : Fin m → BitString n) (g : BooleanFunction n) :
    0 ≤ response k f z g :=
  sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _

theorem at_origin (f : BooleanFunction n) (z : Fin m → BitString n) :
    correlation f z f (fun _ => false) = m := by
  have hs (x : BitString n) : shift (fun _ => false) x = x := by
    funext i; simp [shift]
  simp [correlation,hs,sign_self]

theorem response_self (f : BooleanFunction n) (z : Fin m → BitString n) :
    (m:ℝ)^(2*k) ≤ response k f z f := by
  rw [← at_origin f z]
  exact single_le_sum (f := fun a => (correlation f z f a)^(2*k))
    (fun _ _ => (even_two_mul k).pow_nonneg _) (mem_univ _)

/-- An even order large enough to make the contribution from one
translation visible against all 2^n other contributions. -/
def Resolves (n B k : ℕ) : Prop := 2^(n+1) ≤ B^(2*k)

theorem Resolves.pos (h : Resolves n B k) : 0 < k := by
  by_contra! hk
  unfold Resolves at h
  simp [Nat.eq_zero_of_le_zero hk] at h

theorem contrast {f g : BooleanFunction n} {z : Fin m → BitString n} (hr : Resolves n B k)
    (hB : 0 < B) (hz : ∀ a, (B:ℝ)*|correlation f z g a| < m) :
    2 * response k f z g < (m:ℝ)^(2*k) := by
  have hb : (0:ℝ) < (B:ℝ)^(2*k) := by positivity
  have h : ∑ a, (B:ℝ)^(2*k) * (correlation f z g a)^(2*k) <
      ∑ _a : BitString n, (m:ℝ)^(2*k) := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun a _ => ?_
    rw [← (even_two_mul k).pow_abs (correlation f z g a), ← mul_pow]
    exact pow_lt_pow_left₀ (hz a) (by positivity) (by have := hr.pos; omega)
  rw [← Finset.mul_sum, sum_const, card_univ, rows, nsmul_eq_mul] at h
  have he : (2:ℝ)*(↑(2^n:ℕ)) ≤ (B:ℝ)^(2*k) := by
    unfold Resolves at hr
    rw [pow_succ'] at hr
    exact_mod_cast hr
  apply lt_of_mul_lt_mul_left _ hb.le
  unfold response
  linarith only [h,mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (m:ℝ)^(2*k) by positivity)]

end QGCT.Moments
