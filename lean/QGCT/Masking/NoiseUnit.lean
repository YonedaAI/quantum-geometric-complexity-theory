module

public import QGCT.Masking.NoiseSecond

/-!
# Unit tolerance for higher difference tests

The same sparse-derivative estimate follows from either positive
sample overlap or normalized all-entry error at most one. Successive
differences consume two slots per retained slot.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n d k r q : ℕ} {f g : BooleanFunction n}

theorem Common.constant (h : Common f g k) (hg : Low 1 g) :
    k * edits f g ≤ 2 * (n+1) * 2^n := by
  let s := fun x => if f x ≠ g x then (0:ℤ) else 1
  have he : ∑ x, s x = (2:ℤ)^n - edits f g := by
    have hx (x) : s x = 1 - (if f x ≠ g x then 1 else 0) := by
      unfold s
      split <;> simp
    rw [sum_congr rfl (fun x _ => hx x),sum_sub_distrib,sum_boole]
    simp [BitString,edits]
  apply survival_count s _ (edits_le _ _) he
  have hh (xs : Fin k → BitString n) : 1 ≤ ∑ a, experiment s xs a := by
    obtain ⟨a,b,hu⟩ := h k le_rfl xs
    have ht (i) : f (shift a (xs i)) = g (shift a (xs i)) :=
      (hu i).trans ((hg.constant _).trans (hg.constant _).symm)
    have hx : experiment s xs a = 1 := by simp [experiment,s,ht]
    rw [← hx]
    apply single_le_sum _ (mem_univ _)
    intro c _
    apply prod_nonneg
    intro i _
    unfold s
    split <;> simp
  simpa [BitString] using sum_le_sum (s := univ) (fun xs _ => hh xs)

theorem EntryClose.constant (h : EntryClose f g k 1) (hg : Low 1 g) :
    k * edits f g ≤ 2 * (n+1) * 2^n := by
  let s := signs (combine f g)
  have he : ∑ x, s x = (2:ℤ)^n - 2 * edits f g := by
    have hx (x) : s x = 1 - 2 * (if f x ≠ g x then 1 else 0) := by
      unfold s signs combine
      cases f x <;> cases g x <;> decide
    rw [sum_congr rfl (fun x _ => hx x),sum_sub_distrib,← mul_sum,sum_boole]
    simp [BitString,edits]
  have hs (x) : s x * s x = 1 := by rw [← sq];exact zs_sq _
  apply sign_survival hs he (edits_le _ _)
  intro t ht xs
  let b := zs (g (origin n)) ^ t
  have hb : |b| = 1 := by unfold b; cases g (origin n) <;> simp [abs_pow]
  have hx (a) : experiment s xs a = (∏ i, zs (f (shift a (xs i)))) * b := by
    simp only [experiment,s,signs,combine,zs_xor,hg.constant,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,b]
  have hu : (2:ℤ)^n = zmoment g xs * b := by
    have hb' : b*b = 1 := by rw [← sq,← sq_abs,hb,one_pow]
    simp only [zmoment,hg.constant,prod_const,card_univ,Fintype.card_fin]
    change (2:ℤ)^n = (∑ _ : BitString n, b) * b
    simp [mul_assoc,hb',BitString]
  have hl := (div_le_one (by positivity : (0:ℝ) < 2^n)).mp (h _ ht xs)
  rw [← zmoment_cast,← zmoment_cast] at hl
  have hi : |zmoment f xs - zmoment g xs| ≤ (2:ℤ)^n := by exact_mod_cast hl
  rw [abs_sub_comm,← mul_one |zmoment g xs - zmoment f xs|,← hb,← abs_mul,sub_mul] at hi
  have hh := (le_abs_self _).trans hi
  simp only [hx,← sum_mul]
  change 0 ≤ zmoment f xs * b
  omega

def UnitBound (f g : BooleanFunction n) (d : ℕ) : Prop :=
  Common f g d ∨ EntryClose f g d 1

theorem UnitBound.rare (h : UnitBound f g (2^r*k)) (hg : Low (r+1) g) (hk : 0 < k)
    (hq : 2 * (n+1) * 2^n ≤ k * q) : Rare q r (combine f g) := by
  induction r generalizing f g with
  | zero =>
    rw [pow_zero,one_mul] at h
    change weight (combine f g) ≤ q
    rw [weight_combine]
    apply Nat.le_of_mul_le_mul_left _ hk
    exact (h.elim (fun hc => hc.constant hg) (fun he => he.constant hg)).trans hq
  | succ r ih =>
    intro v
    rw [diff_combine]
    apply ih _ (hg v)
    have he : 2*(2^r*k) ≤ 2^(r+1)*k := by rw [pow_succ];exact le_of_eq (by ring)
    exact h.imp (fun hc => hc.diff he v) (fun ht => ht.diff he v)

theorem EvenClose.unit_rare (h : EvenClose f g (2^r*k) 1) (hg : Low (r+2) g)
    (hk : 0 < k) (hq : 2 * (n+1) * 2^n ≤ k * q) :
    Rare q (r+1) (combine f g) := by
  intro v
  rw [diff_combine]
  exact UnitBound.rare (Or.inr (h.diff v)) (hg v) hk hq

end Noise

end QGCT.Masking
