module

public import QGCT.Masking.QueryFingerprintHalf
public import QGCT.Masking.QueryMomentCount
public import QGCT.Masking.QueryBitScale

/-!
# Asymptotically tight one-sided quantum certification

At the resolving order increase the polynomial multiplier budget.
Every bounded list then has a test with half the truth-table length
in queries, no false positives and high acceptance on average.
The matching leading-order lower bound holds even for tests positive
at a single input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

namespace Coherent.Binary

open Amplifier

variable {n m B t R q : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}

/-- Uniform mean rejection is at most 1/R. All high tables must be rejected. -/
def Broad (D : Probe n m) (t R q : ℕ) : Prop :=
  ∃ A : Experiment n q, CertifiesLow D t A ∧
    R * (∑ f, (1-A.accept f)) ≤ (Fintype.card (BooleanFunction n):ℝ)

theorem broad_of_sparse {D : Probe n m} (hr : 1 < R)
    (hh : R * #(high D t) ≤ #(masks n q)) : Broad D t R q := by
  obtain ⟨A,hA,ha⟩ := Fingerprint.all_masks q (high D t)
  have hp : (0:ℝ) < #(masks n q) := Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [masks]⟩)
  have he : (R:ℝ) * ∑ f, (1-A.accept f) ≤ Fintype.card (BooleanFunction n) := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg R)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  refine ⟨A,⟨?_,fun f hf => hA f (mem_high.mpr hf)⟩,he⟩
  by_contra! hn
  have hz (f) : A.accept f = 0 := (hn f).antisymm (A.range f).1
  simp only [hz,sub_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact ((mul_lt_mul_of_pos_right (Nat.one_lt_cast.mpr hr)
    (show (0:ℝ) < Fintype.card (BooleanFunction n) by positivity))).not_ge (by simpa using he)

theorem broad_half (hb : Bounded B u z) (hm : 0 < m) (hB : 0 < B) (hr : 1 < R)
    (h : (2*R) * (2^(n+1)*(2*t)^t) ≤ B^(2*t)) :
    Broad (labelled u z) t R (2^n/2) := by
  apply broad_of_sparse hr
  have hh := (high_count hb hm hB h).trans (Fingerprint.half_masks n)
  rw [mul_assoc] at hh
  exact le_of_mul_le_mul_left hh (by decide : 0 < 2)

/-- A polynomial budget for inverse-polynomial loss in the full table length. -/
def boost (k n : ℕ) := (n+2)^(k+2)

theorem boost_pos (k n : ℕ) : 0 < boost k n := by unfold boost; positivity

theorem boost_resolves (k n : ℕ) : Resolves n (boost k n) (halfOrder n) :=
  (show 2^(n+1) ≤ (n+2)^(2*halfOrder n) from resolves n).trans
    (Nat.pow_le_pow_left (Nat.le_self_pow (by omega : k+2 ≠ 0) _) _)

theorem room (k n : ℕ) :
    2*(2^n)^(k+1) * (2^(n+1)*(2*halfOrder n)^halfOrder n) ≤
      boost (k+1) n ^ (2 * halfOrder n) := by
  let t := halfOrder n
  have ht : 2*t ≤ (n+2)^2 := by
    have hu : t ≤ n+1 := order_bound n
    nlinarith
  have h₁ : 2 * (2^n)^(k+1) ≤ (2^(n+1))^(k+1) := by
    rw [pow_succ 2 n,mul_pow,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : k+1 ≠ 0) _)
  have h₂ : 2^(n+1) ≤ (n+2)^(2*t) := resolves n
  have h₃ := Nat.mul_le_mul (h₁.trans (Nat.pow_le_pow_left h₂ _))
    (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left ht t))
  apply h₃.trans
  unfold boost
  change _ ≤ ((n+2)^(k+1+2))^(2*t)
  simp only [← pow_mul,← pow_add]
  exact le_of_eq (congrArg ((n+2)^·) (by ring))

theorem boost_half {k : ℕ} (hn : 0 < n) (hb : Bounded (boost (k+1) n) u z) (hm : 0 < m) :
    Broad (labelled u z) (halfOrder n) ((2^n)^(k+1)) (2^n/2) :=
  broad_half hb hm (boost_pos ..)
    (one_lt_pow₀ (one_lt_pow₀ (by decide) hn.ne') (Nat.succ_ne_zero k)) (room k n)

end Coherent.Binary

end QGCT.Masking
