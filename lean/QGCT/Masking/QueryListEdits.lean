module

public import QGCT.Masking.QueryList

/-!
# Finite edit sensitivity of a fixed signed list

No matter how high the moment order, the values only depend on the
m addresses of the list. The normalized discrepancy is at most B² m
per edit divided by the table size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise

namespace Coherent.Amplifier

variable {n m t B : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem correlation_bound (u h : BooleanFunction n) (z : Fin m → BitString n)
    (a : BitString n) (t : ℕ) :
    correlation u z h a ^ (2*t) ≤ (m:ℝ)^(2*t) := by
  rw [← (even_two_mul t).pow_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa [correlation,abs_mul,sign_abs] using abs_sum_le_sum_abs
    (fun i => sign (u (z i)) * sign (h (shift a (z i)))) univ

theorem response_edits (u f g : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    |Moments.response t u z f - Moments.response t u z g| ≤
      ((m * edits f g : ℕ):ℝ) * (m:ℝ)^(2*t) := by
  let E := univ.filter fun x => f x ≠ g x
  let D := univ.biUnion (fun i => E.image (shift (z i)))
  have hd : #D ≤ m * edits f g := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => card_image_le (s := E) (f := shift (z i)))).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact le_rfl
  have hv (a) (ha : a ∉ D) : correlation u z f a = correlation u z g a := by
    apply sum_congr rfl
    intro i _
    apply congrArg (sign (u (z i)) * ·)
    apply congrArg sign
    by_contra h
    exact ha (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨shift a (z i),mem_filter.mpr ⟨mem_univ _,h⟩,by rw [shift_comm a,shift_twice]⟩⟩)
  rw [Moments.response,Moments.response,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, if a ∈ D then (m:ℝ)^(2*t) else 0 := by
      apply sum_le_sum
      intro a _
      split
      · have ht (h : BooleanFunction n) := (even_two_mul t).pow_nonneg (correlation u z h a)
        exact abs_le.mpr ⟨by linarith [ht f,correlation_bound u g z a t],
          by linarith [ht g,correlation_bound u f z a t]⟩
      next ha => simp [hv a ha]
    _ ≤ _ := by
      rw [← sum_filter,show univ.filter (· ∈ D) = D from by ext; simp,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)

theorem checks_edits (he : 0 ≤ ε)
    (hd : edits f g ≤ radius n (B^2*m) ε) : Checks f g t B m ε := by
  intro u z _
  rw [value,value,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n*m^(2*t))]
  have hr := radius_lower (n := n) (k := B^2*m) he
  have hs := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hd)
    (by positivity : (0:ℝ) ≤ 4*((B^2*m:ℕ):ℝ))).trans hr
  push_cast at hs
  by_cases hm : (m:ℝ)^(2*t) = 0
  · simp [hm,he]
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (response_edits u f g z t) (sq_nonneg (B:ℝ))).trans
  push_cast
  have ha : (B:ℝ)^2 * (m:ℝ) * edits f g ≤ ε*2^n := by
    linarith only [hs,show (0:ℝ) ≤ ε*2^n by positivity]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ m^(2*t))]

theorem checks_agreement (ha : Agreement f g (2*t)) (he : 0 ≤ ε) : Checks f g t B m ε := by
  intro u z _
  simpa [value,response_eq ha u z] using he

end Coherent.Amplifier

end QGCT.Masking
