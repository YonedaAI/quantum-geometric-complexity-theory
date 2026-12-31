module

public import QGCT.Gap.RegularThreshold

/-!
# High submodular prices with exponentially small sensitivity

For an insertion allowance 2^(-a), one price reaches 2^k gate units
on almost every singleton whenever k+a is below min(d,n/2) by an
explicit logarithmic term. All estimates count actual truth tables.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter QGCT.Balance

variable {n d k a t : ℕ}

def Abundant (n d t K : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Sensitive d t p ∧
    (univ.filter fun f : BooleanFunction n => p.value {f} < K*b).card ≤ n + 2^(2^n/2)

theorem abundant_of_bounds (hn : 10 ≤ n) (hc : k * multiplier n d t ≤ cutoff n d)
    (hw : 4 * (k * multiplier n d t) ≤ width n) : Abundant n d t k := by
  obtain ⟨p,hp⟩ := near_sqrt hn
  have hb : 0 < multiplier n d t := lt_of_lt_of_le (by decide : 0 < 2) (multiplier_two _ _ _)
  refine ⟨_,Nat.mul_pos hb (budget_pos n),regular d t p,regular_sensitive _ _ _,
    (card_le_card ?_).trans hp⟩
  intro f hf
  obtain ⟨hu,he⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨hu,?_⟩
  have hl := (regular_lower d t p {f}).trans_lt he
  rw [← Nat.mul_assoc] at hl
  have h₁ := Nat.mul_le_mul_right (Balance.budget n) hc
  have h₂ := Nat.mul_le_mul_right (Balance.budget n) hw
  rw [Nat.mul_assoc] at h₂
  omega

def recoveryFactor (n d : ℕ) := voteCost n (min n d) + 1

def overhead (n d : ℕ) := 32*(n+10)*(recoveryFactor n d+n)^2

def slack (n d : ℕ) := Nat.clog 2 (overhead n d)

theorem overhead_poly (D : ℕ → ℕ) : PolynomiallyBounded fun n => overhead n (D n) := by
  have hh := voteCost_poly (PolynomiallyBounded.id.min D)
  unfold overhead recoveryFactor
  fun_prop

theorem multiplier_exact (n d k a : ℕ) :
    2^k * multiplier n d (2^a-1) = 2^(k+a) * recoveryFactor n d := by
  rw [multiplier, Nat.sub_add_cancel (Nat.two_pow_pos a), pow_add, Nat.mul_assoc]
  rfl

theorem cutoff_scale (hd : k + a + slack n d ≤ min n d) :
    2^(k+a) * recoveryFactor n d ≤ cutoff n d := by
  have hs : (recoveryFactor n d+n)*2 ≤ 2^slack n d := by
    apply le_trans _ (Nat.le_pow_clog (by decide) (overhead n d))
    rw [overhead,mul_comm _ 2]
    exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)
  apply Nat.le_sub_of_add_le
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  have hh := Nat.le_mul_of_pos_left n (Nat.two_pow_pos (k+a))
  calc
    _ ≤ 2^(k+a) * ((recoveryFactor n d+n)*2) := by rw [← Nat.mul_assoc,mul_add]; omega
    _ ≤ 2^(k+a) * 2^slack n d := Nat.mul_le_mul_left _ hs
    _ ≤ 2^min n d := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hd

theorem width_scale (hl : 2*(k+a) + slack n d ≤ n) :
    4 * (2^(k+a) * recoveryFactor n d) ≤ width n := by
  have hs : 32*(n+10)*recoveryFactor n d^2 ≤ 2^slack n d :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ n) _)).trans
      (Nat.le_pow_clog (by decide) (overhead n d))
  apply width_iff.mpr
  calc
    _ = 2^(2*(k+a)) * (32*(n+10)*recoveryFactor n d^2) := by
      rw [two_mul (k+a),pow_add]
      ring
    _ ≤ 2^(2*(k+a))*2^slack n d := Nat.mul_le_mul_left _ hs
    _ ≤ 2^n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hl

theorem sensitive_abundance (hn : 10 ≤ n)
    (hd : k + a + slack n d ≤ d) (hl : 2*(k+a) + slack n d ≤ n) :
    Abundant n d (2^a - 1) (2^k) := by
  apply abundant_of_bounds hn
  · rw [multiplier_exact]
    exact cutoff_scale (le_min (by omega) hd)
  rw [multiplier_exact]
  exact width_scale hl

theorem abundance_eventually (D K A : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hd : ∀ᶠ n in atTop, K n + A n + n/m ≤ D n)
    (hl : ∀ᶠ n in atTop, 2*(K n + A n) + n/m ≤ n) :
    ∀ᶠ n in atTop, Abundant n (D n) (2^A n - 1) (2^K n) := by
  filter_upwards [hd,hl,eventually_ge_atTop 10,(overhead_poly D).eventually_lt_two_pow_div hm]
    with n h₁ h₂ hn hs
  have he : slack n (D n) ≤ n/m := Nat.clog_le_of_le_pow hs.le
  exact sensitive_abundance hn (by omega) (by omega)

end QGCT.Gap.Slices
