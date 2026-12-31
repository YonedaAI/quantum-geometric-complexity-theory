module

public import QGCT.Spans.Outside
public import QGCT.Restrictions.Laws

/-!
# Comparing sparse draws before and after removing one outside projection
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

variable {p : ℝ}

theorem cheap_single (hp : 0 ≤ p) (hu : p ≤ 1) (hb : (m:ℝ)*p ≤ 1/4) :
    p*(3/4) ≤ weight p m 1 := by
  have ht : (3:ℝ)/4 ≤ (1-p)^(m-1) := by
    have hh := one_add_mul_le_pow (show -2 ≤ -p by linarith) (m-1)
    have hm : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    rw [← sub_eq_add_neg] at hh
    linarith only [hb,hh,mul_le_mul_of_nonneg_right hm hp]
  rw [weight,pow_one]
  exact mul_le_mul_of_nonneg_left ht hp

theorem compare_mass (hp : 0 ≤ p) (hu : 4*p ≤ 1) (hb : (m:ℝ)*p ≤ 1/16)
    {a : ℕ} (ha : 0 < a) (hh : a ≤ m) :
    2 * weight p m a ≤ weight (4*p) m 1 * weight p m (a-1) := by
  have ht := cheap_single (by linarith : 0 ≤ 4*p) hu (by linarith : m*(4*p) ≤ 1/4)
  have hs : 2*p ≤ weight (4*p) m 1 * (1-p) := by
    have hz := mul_le_mul ht (show 2/3 ≤ 1-p by linarith)
      (by norm_num) (weight_pos (by linarith : 0 ≤ 4*p) hu m 1)
    linarith
  have he : weight p m a = p*(p^(a-1)*(1-p)^(m-a)) := by
    rw [weight,← mul_assoc,← pow_succ',Nat.sub_add_cancel ha]
  have hw : weight p m (a-1) = (1-p)*(p^(a-1)*(1-p)^(m-a)) := by
    rw [weight,show m-(a-1) = m-a+1 by omega,pow_succ',mul_left_comm]
  have hk : 0 ≤ 1-p := by linarith
  rw [he,hw,← mul_assoc 2 p,← mul_assoc (weight (4*p) m 1) (1-p)]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem pair_probability {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (P : α → Prop) (Q : β → Prop) :
    (Restrictions.joint μ ν).prob (fun a => P a.1 ∧ Q a.2) = μ.prob P * ν.prob Q := by
  rw [Law.prob,Restrictions.joint_mean,Law.prob,← Restrictions.scalar]
  apply Restrictions.mean_congr
  intro a
  by_cases h : P a
  · simp [h,Law.prob]
  simp [h]

end QGCT.Spans
