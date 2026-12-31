module

public import QGCT.Gap.DenForced
public import Mathlib.Data.Nat.Dist

/-!
# Integer errors in successive halvings

At a demand with alternating binary digits, any sequence
of integer halvings incurs linear total absolute error.
Errors may have either sign and arbitrary magnitude.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k b : ℕ}

theorem sum_shift (w : Fin (k+1) → ℕ) (hz : w 0 = 0) :
    (∑ i : Fin k, w i.castSucc) ≤ ∑ i : Fin k, w i.succ := by
  have h := Fin.sum_univ_castSucc w
  rw [Fin.sum_univ_succ,hz] at h
  omega

theorem telescope (w : Fin (k+1) → ℕ) (d : Fin k → ℕ) (hz : w 0 = 0)
    (h : ∀ i, 2 * w i.succ ≤ w i.castSucc + d i) :
    (∑ i : Fin k, w i.succ) ≤ ∑ i, d i := by
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,sum_add_distrib] at hs
  have := sum_shift w hz
  omega

def gap (b : ℕ) (y : Fin (k+1) → ℕ) (i : Fin (k+1)) : ℕ :=
  Nat.dist (2^(k-i.val)*b) (2^k*y i)

def mismatch (y : Fin (k+1) → ℕ) (i : Fin k) := Nat.dist (y i.castSucc) (2*y i.succ)

theorem gap_step (b : ℕ) (y : Fin (k+1) → ℕ) (i : Fin k) :
    2 * gap b y i.succ ≤ gap b y i.castSucc + 2^k * mismatch y i := by
  have he : k - i.castSucc.val = k - i.succ.val + 1 := by simp; omega
  rw [gap,gap,mismatch,← Nat.dist_mul_left,← Nat.dist_mul_left,he,pow_succ',
    Nat.mul_assoc,show 2 * (2^k*y i.succ) = 2^k*(2*y i.succ) by ring]
  exact Nat.dist.triangle_inequality _ _ _

theorem gap_lower (hb : 3*b+1 = 2^k) (y : Fin (k+1) → ℕ) (i : Fin k) :
    2^k ≤ 6 * gap b y i.succ := by
  let r := k-i.succ.val
  have hc : 2*2^r ≤ 2^k := by
    rw [← pow_succ']
    have ht : r+1 ≤ k := by unfold r; rw [Fin.val_succ]; omega
    exact Nat.pow_le_pow_right (by decide) ht
  have ha : 2^r ≠ 3 * y i.succ := fun h =>
    (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ⟨_,h⟩)
  have ht : 2^k ≤ Nat.dist (2^k * 2^r) (2^k * (3*y i.succ)) := by
    rw [Nat.dist_mul_left]
    exact Nat.le_mul_of_pos_right _ (Nat.dist_pos_of_ne ha)
  have hu : 3*(2^r*b) + 2^r = 2^k * 2^r := by rw [← hb]; ring
  have hx := Nat.dist.triangle_inequality (2^k*2^r) (3*(2^r*b)) (2^k*(3*y i.succ))
  have hg : Nat.dist (3*(2^r*b)) (2^k*(3*y i.succ)) = 3 * gap b y i.succ := by
    rw [show 2^k*(3*y i.succ) = 3*(2^k*y i.succ) by ring,Nat.dist_mul_left]
    rfl
  have hd : Nat.dist (2^k*2^r) (3*(2^r*b)) = 2^r := by rw [← hu,Nat.dist]; omega
  omega

theorem mismatch_lower (hb : 3*b+1 = 2^k) (y : Fin (k+1) → ℕ) (hy : y 0 = b) :
    k ≤ 6 * ∑ i, mismatch y i := by
  have hz : gap b y 0 = 0 := by simp [gap,hy]
  have ht := telescope (gap b y) _ hz (gap_step b y)
  have hs := sum_le_sum (s := univ) (fun i _ => gap_lower hb y i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum] at hs
  rw [← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^k by positivity)
  exact (Nat.mul_comm _ _).le.trans (hs.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring)))

end QGCT.Gap.Cover.Separate.Lists.Dyadic
