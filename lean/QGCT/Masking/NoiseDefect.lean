module

public import QGCT.Masking.NoiseReadout

/-!
# Approximate periods from noisy even tensors

Average all products of m translated symmetry tests. The average
factors into the m-th power of the bias of the test. This measures
how often the prescribed period or antiperiod fails.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n k m : ℕ} {f g : BooleanFunction n} {v : BitString n} {b : Bool} {ε : ℝ}

def failures (f : BooleanFunction n) (v : BitString n) (b : Bool) :=
  #{x | f (shift v x) ≠ (f x ^^ b)}

theorem defect_sum (f : BooleanFunction n) (v : BitString n) (b : Bool) :
    ∑ x, defect f v b x = (2:ℤ)^n - 2 * failures f v b := by
  have he (x) : defect f v b x =
      1 - 2 * (if f (shift v x) ≠ (f x ^^ b) then 1 else 0) := by
    unfold defect
    cases f x <;> cases f (shift v x) <;> cases b <;> decide
  rw [sum_congr rfl (fun x _ => he x),sum_sub_distrib,← mul_sum,sum_boole]
  simp [failures,BitString]

theorem experiment_average (s : BitString n → ℤ) (m : ℕ) :
    ∑ xs : Fin m → BitString n, ∑ a, experiment s xs a = (2:ℤ)^n * (∑ x, s x)^m := by
  rw [sum_comm]
  have he (a) : ∑ x, s (shift a x) = ∑ x, s x :=
    Equiv.sum_comp (translate a) _
  have hh (a) : ∑ xs : Fin m → BitString n, experiment s xs a = (∑ x, s x)^m := by
    unfold experiment
    rw [← Fintype.prod_sum (fun (_ : Fin m) x => s (shift a x))]
    simp [he a]
  simp [hh,BitString]

theorem EvenClose.product (h : EvenClose f g k ε) (hg : Symmetry g v b) (hm : m ≤ k)
    (xs : Fin m → BitString n) :
    (1 - ε) * 2^n ≤ ((∑ a, experiment (defect f v b) xs a : ℤ) : ℝ) := by
  have hh : zs b ^ m * zmoment g (paired v xs) = (2:ℤ)^n := by
    rw [← defect_moment]
    have h₁ (x) : defect g v b x = 1 := (defect_iff _ _ _ _).mpr (hg x)
    simp [experiment,h₁,BitString]
  have hs : |zs b ^ m| = 1 := by cases b <;> simp [abs_pow]
  have h₁ : (2:ℤ)^n - zs b ^ m * zmoment f (paired v xs) ≤
      |zmoment f (paired v xs) - zmoment g (paired v xs)| := by
    rw [abs_sub_comm,← one_mul |zmoment g (paired v xs) - zmoment f (paired v xs)|,
      ← hs,← abs_mul,mul_sub,hh]
    exact le_abs_self _
  have h₂ := (Int.cast_le (R := ℝ)).mpr h₁
  rw [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_abs] at h₂
  rw [defect_moment]
  linarith only [h₂.trans (h.lower (by omega) ⟨m,rfl⟩ (paired v xs))]

theorem EvenClose.average (h : EvenClose f g k ε) (hg : Symmetry g v b) (hm : m ≤ k) :
    1 - ε ≤ (1 - 2 * (failures f v b : ℝ) / 2^n)^m := by
  have hh := sum_le_sum (s := univ) fun xs _ => h.product hg hm xs
  rw [← Int.cast_sum,experiment_average,defect_sum,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at hh
  have hc : Fintype.card (BitString n) = 2^n := by simp [BitString]
  rw [hc] at hh
  push_cast at hh
  have he : 1 - 2 * (failures f v b : ℝ) / 2^n =
      (2^n - 2 * (failures f v b : ℝ)) / 2^n := by
    rw [sub_div,div_self (by positivity)]
  rw [he,div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  exact le_trans (le_of_eq (by ring)) hh

theorem scaled_bernoulli {δ : ℝ} (hδ : 0 ≤ δ) (hm : δ ≤ 1)
    (he : ε ≤ 1) (h : 1 - ε ≤ (1 - δ)^k) :
    k * δ * (1 - ε) ≤ ε := by
  have hp : (1 + k * δ) * (1 - ε) ≤ 1 := by
    calc
      _ ≤ (1 + δ)^k * (1 - δ)^k :=
        mul_le_mul (one_add_mul_le_pow (by linarith : -2 ≤ δ) k) h (by linarith) (by positivity)
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith))
          (by nlinarith [sq_nonneg δ])
  linarith

theorem EvenClose.failure_bound (h : EvenClose f g k ε) (hg : Symmetry g v b)
    (hk : 0 < k) (he : ε ≤ 1) :
    2 * (k:ℝ) * (1 - ε) * failures f v b ≤ ε * 2^n := by
  have hh := h.average hg (show 1 ≤ k from hk)
  rw [pow_one] at hh
  have ht := scaled_bernoulli (by positivity) (by linarith) he (h.average hg le_rfl)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  exact le_trans (le_of_eq (by ring)) ht

theorem EvenClose.failures_le (h : EvenClose f g k ε) (hg : Symmetry g v b)
    (hk : 0 < k) (he : ε ≤ 1/2) :
    (k:ℝ) * failures f v b ≤ ε * 2^n := by
  apply le_trans _ (h.failure_bound hg hk (by linarith))
  gcongr
  nlinarith

theorem TVClose.failures_le (h : TVClose f g (2*k) ε) (hg : Symmetry g v b)
    (hk : 0 < k) (he : ε ≤ 1/4) :
    (k:ℝ) * failures f v b ≤ 2 * ε * 2^n :=
  EvenClose.failures_le (h.entries _ le_rfl) hg hk (by linarith)

end Noise

end QGCT.Masking
