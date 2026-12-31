module

public import QGCT.Masking.NoiseDegree

/-!
# Overlap of every translated sample controls vanishing differences

At total variation strictly less than one, every tuple has at least
one matching pair of translated rows. For a constant comparison table,
counting these surviving rows bounds the density of wrong bits even
when the overlap is minimal.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n d k r q : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def Common (f g : BooleanFunction n) (d : ℕ) : Prop :=
  ∀ m ≤ d, ∀ xs : Fin m → BitString n, ∃ a b, ∀ i, f (shift a (xs i)) = g (shift b (xs i))

theorem TVClose.common (h : TVClose f g d ε) (he : ε < 1) : Common f g d := by
  intro m hm xs
  let S := univ.image xs
  have hs : #S ≤ d := card_image_le.trans (by simpa using hm)
  have hh := (h S hs).trans_lt he
  rw [tv,div_lt_iff₀ (by positivity : (0:ℝ) < 2 * 2^n),one_mul] at hh
  have hc : variation (translates f) (translates g) S < 2 * Fintype.card (BitString n) := by
    simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact_mod_cast hh
  obtain ⟨a,b,hab⟩ := overlap hc
  refine ⟨a,b,fun i => ?_⟩
  have hi : xs i ∈ S := mem_image_of_mem _ (mem_univ i)
  simpa only [sample,clip_apply _ hi,translates] using congrFun hab (xs i)

theorem Common.diff (h : Common f g d) (hk : 2*k ≤ d) (v : BitString n) :
    Common (Noise.diff f v) (Noise.diff g v) k := by
  intro m hm xs
  obtain ⟨a,b,he⟩ := h (m+m) (by omega) (paired v xs)
  refine ⟨a,b,fun i => ?_⟩
  have hh (u x : BitString n) : shift u (shift v x) = shift v (shift u x) := by
    rw [shift_assoc,shift_assoc,shift_comm u v]
  have h₁ := he (Fin.castAdd m i)
  have h₂ := he (Fin.natAdd m i)
  simp only [paired,Fin.append_left,Fin.append_right,hh] at h₁ h₂
  simp only [Noise.diff,combine,translates,h₁,h₂]

theorem survival_pow {p : ℝ} (hp : 0 ≤ p) (hm : p ≤ 1) (hs : 1 ≤ 2^n * p^k) :
    k * (1-p) ≤ 2 * ((n:ℝ)+1) := by
  let t := k / (n+1)
  have ht : p^t ≥ 1/2 := by
    by_contra! h
    have hh : (n+1)*t ≤ k := Nat.mul_div_le _ _
    have hl : p^k ≤ (1/2:ℝ)^(n+1) := by
      apply (pow_le_pow_of_le_one hp hm hh).trans
      rw [mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by positivity) h.le _
    have hu := hs.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    have he : (2:ℝ)^n * (1/2)^(n+1) = 1/2 := by rw [pow_succ,← mul_assoc,← mul_pow];norm_num
    linarith only [hu,he]
  have hb := scaled_bernoulli (k := t) (δ := 1-p) (ε := 1/2)
    (by linarith) (by linarith) (by norm_num) (by rw [sub_sub_cancel];linarith)
  have hx : (k:ℝ) ≤ (n+1:ℝ) * (t+1) := by
    have h₁ := Nat.mod_lt k (Nat.succ_pos n)
    have h₂ : k ≤ (n+1)*(t+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have hh : k%(n+1) + (n+1)*t = k := Nat.mod_add_div k (n+1)
      exact hh.symm.trans_le ((Nat.add_le_add_right h₁.le _).trans_eq (Nat.add_comm _ _))
    exact_mod_cast h₂
  apply (mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1-p)).trans
  rw [mul_assoc,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem survival_count (s : BitString n → ℤ) (m : ℕ) (hm : m ≤ 2^n)
    (he : ∑ x, s x = (2:ℤ)^n - m)
    (hs : ((2:ℤ)^n)^k ≤ ∑ xs : Fin k → BitString n, ∑ a, experiment s xs a) :
    k * m ≤ 2 * (n+1) * 2^n := by
  rw [experiment_average,he] at hs
  have hh := Int.cast_le (R := ℝ) |>.mpr hs
  push_cast at hh
  let p := ((2:ℝ)^n - m) / 2^n
  have hp : (m:ℝ) ≤ 2^n := by exact_mod_cast hm
  have h₁ : 0 ≤ p := div_nonneg (by linarith) (by positivity)
  have h₂ : p ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have h₃ : 1 ≤ (2:ℝ)^n * p^k := by
    unfold p
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact hh
  have ht := survival_pow h₁ h₂ h₃
  have hx : 1 - p = m / (2:ℝ)^n := by
    unfold p
    rw [sub_div,div_self (by positivity)]
    ring
  rw [hx,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  exact_mod_cast ht

end Noise

end QGCT.Masking
