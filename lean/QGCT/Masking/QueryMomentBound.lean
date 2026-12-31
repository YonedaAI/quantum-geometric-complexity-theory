module

public import QGCT.Masking.QueryReconstruction
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Even moments of weighted independent signs

A coordinate flip plays the role of integration by parts on the
Boolean cube. Pairing complementary terms in the difference quotient
gives the factor 2k+1 at the kth recurrence step.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent.Binary

variable {n d i : ℕ}

theorem exchange_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (i j : ℕ) : x^i*y^j + y^i*x^j ≤ x^(i+j)+y^(i+j) := by
  rw [pow_add,pow_add]
  rcases le_total x y with h|h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h i))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx h j))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h i))
    (sub_nonneg.mpr (pow_le_pow_left₀ hy h j))]

theorem difference_bound (x y : ℝ) (hd : Even d) :
    2 * (∑ i ∈ range (d+1), x^i * y^(d-i)) ≤ (d+1:ℝ) * (x^d + y^d) := by
  have he : (∑ i ∈ range (d+1), x^i * y^(d-i)) =
      ∑ i ∈ range (d+1), y^i * x^(d-i) := by
    simpa using geom_sum₂_comm x y (d+1)
  rw [two_mul]
  nth_rw 2 [he]
  rw [← sum_add_distrib]
  have hh : (d+1:ℝ) * (x^d + y^d) = ∑ _ ∈ range (d+1), (x^d + y^d) := by
    simp [mul_add]
  rw [hh]
  apply sum_le_sum
  intro i hi
  have h := exchange_power (abs_nonneg x) (abs_nonneg y) i (d-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),hd.pow_abs,hd.pow_abs,
    ← abs_pow,← abs_pow,← abs_mul,← abs_pow,← abs_pow,← abs_mul] at h
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans h

def signedSum (v : BitString n → ℝ) (f : BooleanFunction n) := ∑ x, v x * sign (f x)

theorem signed_flip (v : BitString n → ℝ) (f : BooleanFunction n) (x : BitString n) :
    signedSum v f - signedSum v (swapAt x f) = 2*v x*sign (f x) := by
  rw [signedSum,signedSum,← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ x)]
  · cases hx : f x <;> simp [swapAt,hx,sign] <;> ring
  intro y _ hy
  simp [swapAt,hy]

theorem signed_step (v : BitString n → ℝ) (x : BitString n) (hd : Even d) :
    (∑ f, v x * sign (f x) * signedSum v f ^ (d+1)) ≤
      v x ^ 2 * ((d:ℝ)+1) * ∑ f, signedSum v f ^ d := by
  let p (f : BooleanFunction n) := v x * sign (f x) * signedSum v f ^ (d+1)
  let r (f : BooleanFunction n) := signedSum v f ^ d
  let a := v x ^ 2 * ((d:ℝ)+1)
  have he (f : BooleanFunction n) : p f + p (swapAt x f) ≤ a * (r f + r (swapAt x f)) := by
    have hx : sign (swapAt x f x) = -sign (f x) := by cases h : f x <;> simp [swapAt,h,sign]
    have hy := geom_sum₂_mul (signedSum v f) (signedSum v (swapAt x f)) (d+1)
    rw [signed_flip] at hy
    simp only [Nat.add_sub_cancel] at hy
    have hu := mul_le_mul_of_nonneg_left (difference_bound (signedSum v f)
      (signedSum v (swapAt x f)) hd) (sq_nonneg (v x))
    unfold p r a
    rw [hx,mul_neg,neg_mul,← sub_eq_add_neg,← mul_sub,← hy]
    have ht : sign (f x)^2 = 1 := by cases f x <;> simp [sign]
    rw [show v x * sign (f x) * ((∑ i ∈ range (d+1),
          signedSum v f ^ i * signedSum v (swapAt x f) ^ (d-i)) *
          (2*v x*sign (f x))) = v x ^ 2 * (2 * (∑ i ∈ range (d+1),
          signedSum v f ^ i * signedSum v (swapAt x f) ^ (d-i))) * sign (f x)^2 by ring,
      ht,mul_one,mul_assoc (v x ^ 2) ((d:ℝ)+1)]
    exact hu
  have h (l : BooleanFunction n → ℝ) : ∑ f, l (swapAt x f) = ∑ f, l f :=
    Equiv.sum_comp ((swapAt_inv x).toPerm _) _
  have hh := sum_le_sum (s := univ) (fun f _ => he f)
  rw [sum_add_distrib,h,← mul_sum,sum_add_distrib,h] at hh
  change ∑ f, p f ≤ a * ∑ f, r f
  linarith only [hh]

def energy (v : BitString n → ℝ) := ∑ x, v x ^ 2

theorem energy_nonneg (v : BitString n → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem signed_recurrence (v : BitString n → ℝ) (t : ℕ) :
    (∑ f, signedSum v f ^ (2*(t+1))) ≤
      energy v * (2*t+1:ℝ) * ∑ f, signedSum v f ^ (2*t) := by
  have he (f : BooleanFunction n) : signedSum v f ^ (2*(t+1)) =
      ∑ x, v x * sign (f x) * signedSum v f ^ (2*t+1) := by
    rw [show 2*(t+1) = 2*t+1+1 by omega,pow_succ',← sum_mul]
    rfl
  simp only [he]
  rw [sum_comm,energy,sum_mul,sum_mul]
  apply sum_le_sum
  exact fun x _ => by simpa using signed_step v x (even_two_mul t)

theorem signed_bound (v : BitString n → ℝ) (t : ℕ) :
    (∑ f, signedSum v f ^ (2*t)) ≤
      (energy v * (2*t))^t * Fintype.card (BooleanFunction n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hv := energy_nonneg v
    have hu : energy v * (2*t+1) ≤ energy v * (2*((t:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hv
    have ht : energy v * (2*t) ≤ energy v * (2*((t:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hv
    apply (signed_recurrence v t).trans
    rw [Nat.cast_succ,pow_succ',mul_assoc _ (_ ^ t)]
    exact mul_le_mul hu (ih.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity)))
      (sum_nonneg fun _ _ => (even_two_mul t).pow_nonneg _) (by positivity)

end Coherent.Binary

end QGCT.Masking
