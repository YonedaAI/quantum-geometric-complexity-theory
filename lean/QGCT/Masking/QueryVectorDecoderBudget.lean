module

public import QGCT.Masking.QueryVectorExtension

/-!
# Quantitative tradeoff between decoder imbalance and simultaneous lower bounds
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

def DecoderBudget (j p d : ℕ) := 2^d*p^(2^j) ≤ (2^j)^(2^j)

theorem DecoderBudget.balanced (hj : 0<j) : DecoderBudget j (2^(j-1)) (2^j) := by
  rw [DecoderBudget,← pow_mul,← pow_add,← pow_mul]
  rw [add_comm (2^j),← Nat.succ_mul (j-1),show (j-1).succ = j by omega]

theorem decay {N r p : ℕ} (hp : 0<N) (hr : p+r ≤ N) : 2^r * p^N ≤ N^N := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hp
  have hl : 0 < (N:ℝ) := by positivity
  have hv : 0≤1-1/(N:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num) hh)
  have hk : (1-1/(N:ℝ))^N ≤ 1/2 := by
    have hw : 1-(1-(1-1/(N:ℝ))^N) ≤ (1-1/(N:ℝ))^N := by rw [sub_sub_cancel]
    have hu := Noise.scaled_bernoulli (by positivity) (sub_nonneg.mp hv)
      (sub_le_self _ (pow_nonneg hv N)) hw
    rw [mul_one_div_cancel hl.ne',sub_sub_cancel] at hu
    linarith only [hu]
  have hc : (p:ℝ)/N ≤ (1-1/(N:ℝ))^r := by
    have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(N:ℝ)) by linarith only [hv]) r
    rw [← sub_eq_add_neg,mul_neg,mul_one_div] at ht
    apply le_trans _ ht
    have h' : (p:ℝ)+r ≤ N := by exact_mod_cast hr
    rw [← sub_eq_add_neg,le_sub_iff_add_le,← add_div,div_le_iff₀ hl,one_mul]
    exact h'
  have hu := pow_le_pow_left₀ (by positivity) hc N
  rw [← pow_mul,mul_comm r, pow_mul,div_pow] at hu
  have hw := hu.trans (pow_le_pow_left₀ (pow_nonneg hv N) hk r)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hw
  exact_mod_cast hw

theorem DecoderBudget.of_minority (h : p+d≤2^j) : DecoderBudget j p d :=
  decay (by positivity) h

def decoders (j p s : ℕ) := {π : BooleanFunction j | SpreadOut π p ∧ Cheap s π}

theorem decoder_count (j p s : ℕ) : (decoders j p s).ncard ≤ 2^classExponent j s := by
  apply le_trans _ (show {π : BooleanFunction j | Cheap s π}.ncard ≤ 2^classExponent j s from
    by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card];exact class_card ..)
  exact Set.ncard_mono fun _ h => h.2

theorem DecoderBudget.protect {r : ℕ} (h : DecoderBudget j p l) (φ : BitString j → BitString n)
    (hc : d + classExponent j m + loss n k r ≤ l) :
    ∃ T : BitString d → Payload j, Additive T ∧
      ∀ x, x ≠ origin d → Protected φ (decoders j p m) k r (T x) := by
  apply Parallel.protect (p:=p) φ (decoders j p m) (fun _ hπ => hπ.1)
  apply le_trans _ (show 2^l*p^(2^j) ≤ (2^j)^(2^j) from h)
  rw [← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) hc)
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (decoder_count ..))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
