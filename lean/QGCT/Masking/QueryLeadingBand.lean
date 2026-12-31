module

public import QGCT.Masking.QueryLeadingEstimates

/-!
# Dimension ratios and integer cutoffs

Write n = p + r with p the integer logarithm of the gate budget.
Both p/r and r/p are bounded by a fixed D. An accuracy parameter
P prescribes the multiplicative tolerance (P+1)/P.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {D P p r s q : ℕ}

structure Band (D p r s : ℕ) : Prop where
  pos : 0 < p
  left : p ≤ D*r
  right : r ≤ D*p
  lower : 2^p ≤ s
  upper : s < 2^(p+1)

theorem Band.rpos (h : Band D p r s) : 0 < r := by
  by_contra! hr
  have h' := h.left
  rw [Nat.eq_zero_of_le_zero hr,mul_zero] at h'
  exact h.pos.not_ge h'

theorem Band.ps (h : Band D p r s) : p < s :=
  Nat.lt_two_pow_self.trans_le h.lower

def quota (P p s r : ℕ) := P*(p*s)/((P+1)*r)

def limit (P p s r : ℕ) := (P+1)*(p*s)/(P*r)

theorem quota_iff (hr : 0 < r) :
    q ≤ quota P p s r ↔ (P+1)*(r*q) ≤ P*(p*s) := by
  rw [quota,Nat.le_div_iff_mul_le (by positivity),mul_comm q,mul_assoc]

theorem limit_iff (hP : 0 < P) (hr : 0 < r) :
    q ≤ limit P p s r ↔ P*(r*q) ≤ (P+1)*(p*s) := by
  rw [limit,Nat.le_div_iff_mul_le (by positivity),mul_comm q,mul_assoc]

theorem quota_bound (hP : 0 < P) (hr : 0 < r) (h : q ≤ quota P p s r) :
    r*q ≤ p*s := by
  apply Nat.le_of_mul_le_mul_left _ hP
  exact (Nat.mul_le_mul_right _ (Nat.le_succ P)).trans ((quota_iff hr).mp h)

theorem limit_bound (hP : 0 < P) (h : Band D p r s) :
    limit P p s r ≤ 2*D*s := by
  have hq := (limit_iff hP h.rpos).mp (le_refl (limit P p s r))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hP h.rpos)
  rw [mul_assoc]
  apply hq.trans
  calc
    _ ≤ 2*P*(D*r*s) := by gcongr; omega; exact h.left
    _ = _ := by ring

theorem quota_limit (hP : 0 < P) (hr : 0 < r) :
    quota P p s r ≤ limit P p s r := by
  apply (limit_iff hP hr).mpr
  exact Nat.mul_le_mul (Nat.le_succ _) (quota_bound hP hr (le_refl _))

theorem capacity (h : Band D p r s) :
    2*D*s ≤ 2^(p+(D+2)) := by
  rw [pow_add,pow_add 2 D]
  have hs := h.upper
  rw [pow_succ] at hs
  calc
    _ ≤ 2*2^D*(2^p*2) := by gcongr; exact Nat.lt_two_pow_self.le
    _ = _ := by ring

theorem quota_lower (hP : 0 < P) (hp : 2*D ≤ p) (hs : 2^p ≤ s)
    (hr : 0 < r) (hr' : r ≤ D*p) :
    2^p ≤ quota P p s r * 2^(D+2) := by
  let q := quota P p s r
  have hpos : 0 < (P+1)*r := by positivity
  have ht : 2*D ≤ s := hp.trans (Nat.lt_two_pow_self.le.trans hs)
  have hq : 1 ≤ q := by
    apply (quota_iff hr).mpr
    rw [mul_one]
    calc
      _ ≤ 2*P*(D*p) := by gcongr; omega
      _ = P*(p*(2*D)) := by ring
      _ ≤ P*(p*s) := by gcongr
  have hp' : 0 < p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hr'
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < P*p)
  have hf : P*(p*s) < (P+1)*r*(q+1) := Nat.lt_mul_div_succ _ hpos
  calc
    _ ≤ P*(p*s) := by rw [mul_assoc]; gcongr
    _ ≤ (P+1)*r*(q+1) := hf.le
    _ ≤ 2*P*(D*p)*(2*q) := by gcongr <;> omega
    _ = P*p*(q*(D*2^2)) := by ring
    _ ≤ P*p*(q*2^(D+2)) := by rw [pow_add]; gcongr; exact Nat.lt_two_pow_self.le

end Coherent.Leading

end QGCT.Masking
