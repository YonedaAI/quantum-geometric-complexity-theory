module

public import QGCT.Batch.Characterization
public import QGCT.Submodular.Abundance
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Nat.Log

/-!
# Counting functions of bounded optimal submodular price

Choose the width of the abundance construction from the desired price
threshold. A function of low optimal price is exceptional for this single
price. The resulting logarithmic class size is quadratic in the threshold
up to a logarithmic factor. The statement has no asymptotic restrictions
on the threshold or the input length.
-/

@[expose] public section

noncomputable section

namespace QGCT.Voting

open scoped Classical
open Cslib Finset

def classExponent (n s : ℕ) : ℕ :=
  (Nat.log 2 (4*(s+1)+n) * 2 + 10) * (4*(s+1))^2 + 1

theorem class_branch (m : ℕ) : 160 * m^2 ≤ 2^(Nat.log 2 m * 2 + 10) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hh := Nat.pow_le_pow_left h.le 2
  rw [pow_succ 2 (Nat.log 2 m), mul_pow, ← pow_mul] at hh
  rw [pow_add]
  linarith only [hh, Nat.zero_le (2^(Nat.log 2 m * 2))]

theorem class_card_raw (n s : ℕ) :
    Fintype.card {g : BooleanFunction n // Batch.maximumPrice {g} ≤ (s : ℝ)} ≤
      n + 2^((Nat.log 2 (4*(s+1)+n) * 2 + 10) * (4*(s+1))^2) := by
  let M := 4*(s+1)
  let L := Nat.log 2 (M+n) * 2 + 10
  have hm : 4 ≤ M := by unfold M; omega
  have hl : 1 ≤ L := by unfold L; omega
  obtain ⟨p, hp⟩ := Balance.abundance n hm hl (class_branch _)
  have hb : 0 < L * (2*M+1) := Nat.mul_pos hl (by omega)
  rw [Fintype.card_subtype]
  refine le_trans (card_le_card ?_) hp
  intro f hf
  have hs := (Batch.price_le_maximum p hb {f}).trans (mem_filter.mp hf).2
  have he := (div_le_iff₀ (show (0 : ℝ) < L * (2*(M:ℝ)+1) by exact_mod_cast hb)).mp
    (show (p.value {f} : ℝ) / (L * (2*(M:ℝ)+1)) ≤ s by push_cast at hs; exact hs)
  have ht : p.value {f} ≤ s * (L * (2*M+1)) := by exact_mod_cast he
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 ht) (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by unfold M; omega) hb)

theorem class_card (n s : ℕ) :
    Fintype.card {g : BooleanFunction n // Batch.maximumPrice {g} ≤ (s : ℝ)} ≤
      2 ^ classExponent n s := by
  let M := 4*(s+1)
  let L := Nat.log 2 (M+n) * 2 + 10
  have h : n ≤ 2^(L*M^2) := by
    apply (Nat.le_add_left n M).trans
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M+n)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by unfold L; omega : (Nat.log 2 (M+n)).succ ≤ L)
      (Nat.le_mul_of_pos_right L (by unfold M; positivity))
  apply (class_card_raw n s).trans
  change n + 2^(L*M^2) ≤ 2^(L*M^2 + 1)
  rw [pow_succ 2 (L*M^2)]
  omega

theorem classExponent_le (n s : ℕ) : classExponent n s ≤ 289 * (n+s+1)^3 := by
  let u := n+s+1
  have hl : Nat.log 2 (4*(s+1)+n) * 2 + 10 ≤ 18*u := by
    have h := Nat.log_le_self 2 (4*(s+1)+n)
    unfold u
    omega
  have hm : 4*(s+1) ≤ 4*u := by unfold u; omega
  have hu : 1 ≤ u^3 := Nat.pow_pos (by unfold u; omega)
  unfold classExponent
  apply (Nat.add_le_add_right (Nat.mul_le_mul hl (Nat.pow_le_pow_left hm 2)) 1).trans
  change 18*u * (4*u)^2 + 1 ≤ 289*u^3
  linarith only [hu]

theorem classExponent_poly {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => classExponent n (s n)) := by
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.mp hs
  refine polynomiallyBounded_iff_le.mpr ⟨289*(c+1)^3, (d+1)*3, fun n => ?_⟩
  have hh : n+s n+1 ≤ (c+1)*(n+1)^(d+1) := by
    have h₁ := (hc n).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (Nat.succ_pos n) (show d ≤ d+1 by omega)))
    have h₂ : n+1 ≤ (n+1)^(d+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n)
        (show 1 ≤ d+1 by omega)
    change s n ≤ c * (n+1)^(d+1) at h₁
    rw [Nat.add_mul, Nat.one_mul]
    omega
  apply (classExponent_le _ _).trans
  rw [pow_mul, Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left 289 (Nat.pow_le_pow_left hh 3)

end QGCT.Voting
