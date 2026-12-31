module

public import QGCT.Masking.QueryEntropyBound
public import QGCT.Masking.QueryCircuitPatterns

/-!
# Relating support size and circuit description length

Write B for the logarithmic class bound, and d for one plus the
ceiling logarithm of the ratio 2^n/B. In the large budget range
a support size of order B/d has a sufficiently small sparse circuit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Entropy

open Interpolation (bits bits_scale Dense)

variable {n s r k A u : ℕ}

def gap (n s : ℕ) := n+1 - Nat.log 2 (bits n s)

theorem bounds (hn : 16 ≤ n) (hs : n+1 ≤ s) (hu : bits n s ≤ 2^n) :
    1 ≤ gap n s ∧ gap n s ≤ n+1 ∧
    n+1 = gap n s + Nat.log 2 (bits n s) ∧ s ≤ bits n s := by
  have he : Nat.log 2 (bits n s) ≤ n :=
    (Nat.log_mono_right hu).trans_eq (Nat.log_pow (by decide) _)
  have h₁ : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  unfold gap
  exact ⟨by omega,by omega,by omega,(Nat.le_mul_of_pos_right _ h₁).trans (bits_scale hn hs).1⟩

theorem dyadic_upper {d : ℕ} (hd : 0 < d) : 2^Nat.clog 2 d ≤ 2*d := by
  rcases eq_or_lt_of_le (show 1 ≤ d from hd) with h|h
  · subst d
    norm_num
  have hh := Nat.pow_pred_clog_lt_self 2 h
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h),pow_succ']
  exact Nat.mul_le_mul_left _ hh.le

structure Scale (n s r k : ℕ) : Prop where
  le : k ≤ n
  large : Nat.log 2 s ≤ 2*(k+2)
  short : n+1-k ≤ (r+2) * gap n s
  lower : gap n s * 2^r * 2^k ≤ bits n s
  upper : bits n s ≤ 4 * gap n s * 2^r * 2^k

theorem exists_scale (hn : 16 ≤ n) (hs : n^6 ≤ s) (hu : bits n s ≤ 2^n)
    (hr : 2^(r+1) ≤ n) : ∃ k, Scale n s r k := by
  have hv : n+1 ≤ s := by
    have hh := (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 6)).trans hs
    nlinarith
  obtain ⟨ha,hb,hc,hd⟩ := bounds hn hv hu
  let d := gap n s
  let j := Nat.clog 2 d
  let l := Nat.log 2 (bits n s)
  have hi : j ≤ Nat.log 2 n+1 := Nat.clog_le_of_le_pow
    (hb.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hh : Nat.log 2 n * 6 ≤ l := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) _).trans (hs.trans hd)
  have hm : 2*(j+r) ≤ l := by omega
  let k := l-(j+r)
  have he : j+r+k = l := by unfold k; omega
  change n+1 = d+l at hc
  have hj : j ≤ d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hv' : d ≥ 1 := ha
  refine ⟨k,?_,?_,?_,?_,?_⟩
  · omega
  · have hx : Nat.log 2 s ≤ l := Nat.log_mono_right hd
    omega
  · change n+1-k ≤ (r+2)*d
    linarith only [hc,he,hj,Nat.mul_le_mul_left r hv',Nat.sub_add_cancel (by omega : k ≤ n+1)]
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) d))).trans
    change 2^j * 2^r * 2^k ≤ _
    rw [← pow_add,← pow_add,he]
    exact Nat.pow_log_le_self _ (by omega)
  have hp : bits n s ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bits n s)).le
  apply hp.trans
  rw [pow_succ',← he,pow_add,pow_add]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (dyadic_upper hv')))).trans_eq
  change 2*(2*d*2^r*2^k) = 4*d*2^r*2^k
  ring

end Coherent.Entropy

end QGCT.Masking
