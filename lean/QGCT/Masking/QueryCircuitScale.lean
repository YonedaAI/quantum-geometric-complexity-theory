module

public import QGCT.Masking.QueryCircuitSpan
public import QGCT.Masking.NoiseOrderLower

/-!
# The resolving query order for one-sided circuit lower bounds

For every polynomial size threshold s at least 6n, the order of
the first positive test vanishing on all size-s circuits is
Θ((s/n) log n). A constant multiple of the lower obstruction gives
one test with exponentially small mean loss and no false positives
even on the full translation cloud.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Table

open Witness

variable {n s q d : ℕ}

theorem limb_bound (hn : 16 ≤ n) (hs : 6*n ≤ s) (hu : s ≤ n^d) :
    Nat.clog 2 (n+s+1) ≤ 4*Sparse.width n*(d+1) := by
  have hi : 4 ≤ Nat.log 2 n := (show 4 = Nat.log 2 16 by decide).trans_le
    (Nat.log_mono_right hn)
  have hh : n ≤ 2^(4*Sparse.width n) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold Sparse.width; omega))
  rw [Nat.clog_le_iff_le_pow (by decide),pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hh _)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul hu (show 2 ≤ n by omega))
  omega

theorem exponent_bound (hn : 16 ≤ n) (hs : 6*n ≤ s) (hu : s ≤ n^d) :
    circuitBits n s + (circuitBits n s + n) ≤ n/2 * (1024*(d+1)*lowBudget n s) := by
  have hc := limb_bound hn hs hu
  have hi : 4 ≤ Nat.log 2 n := (show 4 = Nat.log 2 16 by decide).trans_le
    (Nat.log_mono_right hn)
  let w := Sparse.width n * (d+1)
  have hw : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by unfold Sparse.width; omega) (Nat.succ_ne_zero _))
  have hh : circuitBits n s + (circuitBits n s+n) ≤ 28*s*w := by
    unfold circuitBits
    have he : Nat.clog 2 (n+s+1) ≤ 4*w := by unfold w; linarith only [hc]
    have h₁ := Nat.mul_le_mul_right s he
    have h₂ := Nat.mul_le_mul_right w (show 8 ≤ s by omega)
    have h₃ := Nat.mul_le_mul_left s hw
    linarith only [h₁,h₂,h₃,he,hs]
  apply hh.trans
  have hm : 1 ≤ s/(6*n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have hv : s ≤ 12 * (s/(6*n))*n := by
    have ht := Nat.lt_mul_div_succ s (by omega : 0 < 6*n)
    linarith only [ht,Nat.mul_le_mul_left n hm]
  have hb : 28*s ≤ (n/2)*1024*(s/(6*n)) := by
    linarith only [hv,Nat.mul_le_mul_right (s/(6*n)) (show 2*n ≤ 5*(n/2) by omega)]
  apply (Nat.mul_le_mul_right w hb).trans_eq
  unfold lowBudget w
  ring

theorem lowBudget_poly {S : ℕ → ℕ} (hs : PolynomiallyBounded S) :
    PolynomiallyBounded (fun n => lowBudget n (S n)) := by
  have hp : PolynomiallyBounded (fun n => S n * n) := by fun_prop
  exact hp.mono_of_le fun n => Nat.mul_le_mul (Nat.div_le_self ..)
    ((Nat.div_le_self ..).trans (Nat.log_le_self ..))

theorem resolution {S : ℕ → ℕ} (hs : PolynomiallyBounded S)
    (hl : ∀ᶠ n in atTop, 6*n ≤ S n) :
    ∃ C : ℕ, ∀ᶠ n in atTop, 0 < lowBudget n (S n) ∧
      (∀ q, q ≤ lowBudget n (S n) →
        (matrix (circuits n (S n)) q).rank = #(masks n q)) ∧
      (∀ q, C * lowBudget n (S n) ≤ q →
        2^(circuitBits n (S n)) * (matrix (circuits n (S n)) q).rank ≤ #(masks n q)) := by
  obtain ⟨d,hd⟩ := hs
  let C := 1024*(d+1)
  have hp := lowBudget_poly (S := S) ⟨d,hd⟩
  obtain ⟨j,hj⟩ : PolynomiallyBounded (fun n => C * lowBudget n (S n)) := by fun_prop
  refine ⟨C,?_⟩
  filter_upwards [hl,hd,hj,Noise.block_growth 1 j,eventually_ge_atTop 16]
    with n h₁ h₂ h₃ h₄ hn
  have hi : 4 ≤ Nat.log 2 n := (show 4 = Nat.log 2 16 by decide).trans_le
    (Nat.log_mono_right hn)
  have hm : 1 ≤ S n/(6*n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  refine ⟨Nat.mul_pos hm (by unfold Sparse.width; omega),
    fun q hq => (saturated_both hn h₁ hq).1,?_⟩
  intro q hq
  apply (Nat.mul_le_mul_left _ ((cloud_bound _ _).trans
    (Nat.mul_le_mul_right _ (circuits_card ..)))).trans
  rw [← pow_add,← pow_add]
  apply (Nat.pow_le_pow_right (by decide) (exponent_bound hn h₁ h₂)).trans
  have hq' : 2^(n/2)*(C * lowBudget n (S n)) ≤ 2^n := by
    apply (Nat.mul_le_mul_left _ (h₃.trans h₄.le)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by norm_num; omega)
  apply (masks_lower hq').trans
  refine card_le_card ?_
  intro U hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans hq⟩

end Coherent.Table

end QGCT.Masking
