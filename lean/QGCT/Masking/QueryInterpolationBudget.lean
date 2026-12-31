module

public import QGCT.Masking.QueryInterpolationBound

/-!
# Arbitrary interpolation up to the circuit description length

For all sufficiently large n and every budget s at least 90n,
arbitrary labels on a sufficiently small absolute fraction of the
circuit description length are realized within budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Interpolation

variable {n s : ℕ}

def bits (n s : ℕ) := circuitBits n s + n

theorem bits_scale (hn : 16 ≤ n) (hs : n+1 ≤ s) :
    s * Nat.log 2 s ≤ bits n s ∧ bits n s + 1 ≤ 16*s*Nat.log 2 s := by
  let h := Nat.clog 2 (n+s+1)
  have h₁ : Nat.log 2 s ≤ h := (Nat.log_mono_right (by omega : s ≤ n+s+1)).trans
    (Nat.log_le_clog ..)
  have h₂ : h ≤ Nat.log 2 s + 2 := by
    unfold h
    rw [Nat.clog_le_iff_le_pow (by decide),pow_succ]
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    omega
  have h₃ : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  change s * Nat.log 2 s ≤ h+(3+h*2)*s+h+n ∧ h+(3+h*2)*s+h+n+1 ≤ _
  constructor
  · linarith only [Nat.mul_le_mul_left s h₁,Nat.zero_le h,Nat.zero_le n,Nat.zero_le s,
      Nat.zero_le (s*h)]
  linarith only [Nat.mul_le_mul_left s h₂,Nat.mul_le_mul_left s h₃,
    Nat.mul_le_mul_left (Nat.log 2 s) (show 2 ≤ s by omega),h₂,hs,hn]

theorem budget : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 90*n ≤ s →
    ∀ S : Finset (BitString n), C * #S ≤ bits n s + 1 →
    ∀ f : BooleanFunction n, ∃ g : BooleanFunction n, Fits S f g ∧ size g ≤ s := by
  obtain ⟨A,hA⟩ := total
  refine ⟨128*(A+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (2^(8*A))]
    with n hn hn'
  intro s hs S hS f
  let k := Nat.clog 2 (s+#S)
  have hu : #S ≤ 2^k := (Nat.le_add_left _ s).trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨g,hg,hc⟩ := hA n hn k S hu f
  have hp : 2^k ≤ 2*(s+#S) := by
    have hh := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < s+#S)
    have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
    rw [← Nat.succ_pred_eq_of_pos hk,pow_succ']
    exact Nat.mul_le_mul_left _ hh.le
  have hl : Nat.log 2 s ≤ k := (Nat.log_mono_right (Nat.le_add_right s (#S))).trans
    (Nat.log_le_clog ..)
  have ht : 8*A ≤ k := (Nat.le_log_of_pow_le (by decide) (hn'.trans (by omega : n ≤ s))).trans hl
  have hb := hS.trans (bits_scale hn (by omega : n+1 ≤ s)).2
  refine ⟨g,hg,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
  apply hc.trans
  linarith only [Nat.mul_le_mul_left A hp,Nat.mul_le_mul_right s ht,hb,
    Nat.mul_le_mul_left s hl,Nat.mul_le_mul_left (k+2) hs,Nat.zero_le s,Nat.zero_le (#S)]

end Coherent.Interpolation

end QGCT.Masking
