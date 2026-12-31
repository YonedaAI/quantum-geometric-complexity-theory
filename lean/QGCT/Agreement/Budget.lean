module

public import QGCT.Agreement.Widths

/-!
# Uniform polynomial range for the sharp sample bounds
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

open Filter
variable {s A J B : ℕ}

theorem cost_scale (hJ : 0 < J) (hk : k ≤ 2*J) :
    cost (8*J) k ≤ 1000*J^2 := by
  have hv := Nat.mul_le_mul_right (6*(8*J+1)) hk
  unfold cost
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) J]

theorem admissible_length (hB : B ≤ 2^J) (hk : k ≤ 2*J) :
    (B^2 * 2^k)^2 ≤ 2^(8*J) := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hB 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) 2).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_budget (hA : 1 ≤ A) (hc : 1000*(lengthScale A n)^2 ≤ n)
    (hs : 600*A*n ≤ s) (hk : k ≤ 2 * lengthScale A n)
    (hw : Nat.log 2 s ≤ k) (hL : 4*2^k ≤ s * Nat.log 2 s) :
    k*(32*A*(9*n) + cost (8*lengthScale A n) k) + 2*2^k ≤ k*s := by
  have hp : 0 < lengthScale A n := by unfold lengthScale; positivity
  have ht := (cost_scale hp hk).trans hc
  have hx : 2 * (32*A*(9*n) + cost (8*lengthScale A n) k) ≤ s := by
    nlinarith [Nat.mul_le_mul_right n hA]
  linarith only [Nat.mul_le_mul_left k hx,Nat.mul_le_mul_left s hw,hL]

theorem fits_order (hA : 1 ≤ A) (hc : 1000*(lengthScale A n)^2 ≤ n) :
    8 * lengthScale A n + 2 * Nat.clog 2 (n+2) ≤ 2 * halfOrder n := by
  let L := Nat.log 2 n + 2
  let J := lengthScale A n
  have hu : n+2 ≤ 2^L := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n+2 ≤ 2^(Nat.log 2 n+1+1)
    rw [pow_succ]
    omega
  have hv : Nat.clog 2 (n+2) ≤ L := (Nat.clog_le_iff_le_pow (by decide)).mpr hu
  have hb := (resolves n).trans (Nat.pow_le_pow_left hu _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hb
  have hj : L ≤ J := Nat.le_mul_of_pos_left _ hA
  apply Nat.le_of_mul_le_mul_left _ (by unfold L; omega : 0 < L)
  change L*(8*J+2*Nat.clog 2 (n+2)) ≤ L*(2*halfOrder n)
  apply (Nat.mul_le_mul hj (show 8*J+2*Nat.clog 2 (n+2) ≤ 10*J by omega)).trans
  change 1000 * J^2 ≤ n at hc
  nlinarith

structure Calibration (n s A k : ℕ) : Prop where
  enough : 16 ≤ n
  scale : 1000 * (lengthScale A n)^2 ≤ n
  fits : affordable n s (32*A) (8 * lengthScale A n) k
  low : 4*2^k ≤ s * Nat.log 2 s
  high : s * Nat.log 2 s < 8*2^k
  top : k ≤ 2 * lengthScale A n

theorem calibration (hA : 1 ≤ A) : ∀ᶠ n in atTop, ∀ s, 600*A*n ≤ s → s ≤ n^A →
    ∃ k, Calibration n s A k := by
  obtain ⟨k₀,hk₀⟩ := table_budget
  filter_upwards [short A,eventually_ge_atTop 256,eventually_ge_atTop (2^k₀)] with n hc hn ht
  intro s hs hu
  have hs' : n ≤ s := (Nat.le_mul_of_pos_left _ (by positivity)).trans hs
  obtain ⟨k,hw,hk,_,hl,hh⟩ := width_choice (hn.trans hs')
  have hp : k₀ ≤ k := (Nat.le_log_of_pow_le (by decide) (ht.trans hs')).trans hw
  have he : Nat.log 2 s ≤ lengthScale A n :=
    (Nat.log_mono_right (hu.trans (window_power n A))).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have hu' : k ≤ 2 * lengthScale A n := by omega
  exact ⟨k,by omega,hc,hk₀ _ hp _ _ _ _ (cost_budget hA hc hs hu' hw hl),hl,hh,hu'⟩
end QGCT.Agreement
