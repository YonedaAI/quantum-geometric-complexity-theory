module

public import QGCT.Masking.QueryCycleLift

/-!
# A four-unit lattice for even translated moments

The product of all signs in an even translated parity is one. So
the number of negative signs is even and the unnormalized moment
is congruent to the space size modulo four.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity
open scoped Classical

namespace Coherent.Cycles

variable {n c k : ℕ} {f g : BooleanFunction n} {δ : ℝ}

theorem four (f : BooleanFunction n) (xs : Fin (2*k) → BitString n) (hn : 2 ≤ n) :
    (4:ℤ) ∣ zmoment f xs := by
  let Y := fun a => ∏ i, zs (f (shift a (xs i)))
  have he (a) : Y a = 1 ∨ Y a = -1 := by
    apply sq_eq_one_iff.mp
    unfold Y
    rw [← prod_pow]
    simp
  have hh : ∏ a, Y a = 1 := by
    have hx (x : BitString n) : ∏ a, zs (f (shift a x)) = ∏ y, zs (f y) :=
      Fintype.prod_equiv (translate x) _ _ (fun a => by rw [translate_apply,shift_comm])
    unfold Y
    rw [prod_comm]
    simp only [hx,prod_const,card_univ,Fintype.card_fin,pow_mul]
    rw [← prod_pow]
    simp
  let S := univ.filter (fun a => Y a = -1)
  have hp : (-1:ℤ)^#S = 1 := by
    apply Eq.trans _ hh
    rw [show (-1:ℤ)^#S = ∏ _a ∈ S, (-1:ℤ) from (prod_const ..).symm]
    unfold S
    rw [prod_filter]
    apply prod_congr rfl
    intro a _
    rcases he a with h|h <;> simp [h]
  have hs : Even #S := by
    by_contra hn
    rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hp
    norm_num at hp
  have ht : zmoment f xs = (2:ℤ)^n - 2*#S := by
    have hu (a) : Y a = 1 - 2*(if Y a = -1 then 1 else 0) := by
      rcases he a with h|h <;> norm_num [h]
    change ∑ a, Y a = _
    rw [sum_congr rfl (fun a _ => hu a),sum_sub_distrib,← mul_sum,sum_const,
      card_univ,rows,nsmul_eq_mul]
    simp [S]
  rw [ht]
  obtain ⟨s,h⟩ := hs
  exact dvd_sub (by simpa using pow_dvd_pow (2:ℤ) hn) (by rw [h]; exact ⟨s,by push_cast;ring⟩)

theorem abs_four (f : BooleanFunction n) (xs : Fin (2*k) → BitString n) (hn : 2 ≤ n) :
    (4:ℤ) ∣ |zmoment f xs| := by
  rcases le_total 0 (zmoment f xs) with he|he
  · rw [abs_of_nonneg he]
    exact four f xs hn
  rw [abs_of_nonpos he,dvd_neg]
  exact four f xs hn

theorem gap_four (xs : Fin (2*k) → BitString n) (hn : 2 ≤ n)
    (h : |moment g xs| < |moment f xs|) :
    |moment g xs|+4 ≤ |moment f xs| := by
  rw [← zmoment_cast,← zmoment_cast] at h ⊢
  have hl : |zmoment g xs| < |zmoment f xs| := by exact_mod_cast h
  obtain ⟨a,ha⟩ := abs_four f xs hn
  obtain ⟨b,hb⟩ := abs_four g xs hn
  exact_mod_cast (show |zmoment g xs|+4 ≤ |zmoment f xs| by omega)

theorem differing_four (xs : Fin (2*k) → BitString n) (hn : 2 ≤ n)
    (h : |moment g xs| < |moment f xs|) :
    4*|moment f xs|^c ≤ |moment f xs ^ (c+1) - moment g xs ^ (c+1)| := by
  apply le_trans _ (abs_sub_abs_le_abs_sub _ _)
  rw [abs_pow,abs_pow,pow_succ,pow_succ]
  have he := mul_le_mul_of_nonneg_left (gap_four xs hn h) (pow_nonneg (abs_nonneg (moment f xs)) c)
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h.le c)
    (abs_nonneg (moment g xs))
  linarith only [he,hh]

theorem Close.raise_four (h : Close f g (c+1) (2*k) (2*δ)) (hn : 2 ≤ n) (t : ℕ) :
    Close f g (2*(c*t)) (2*k) ((δ/2)^(2*t)) := by
  intro xs
  rcases lt_trichotomy |moment f xs| |moment g xs| with he|he|he
  · rw [abs_sub_comm]
    apply raise_even he.le
    linarith only [differing_four (c := c) xs hn he,h.symm xs]
  · rw [← (even_two_mul _).pow_abs (moment f xs),← (even_two_mul _).pow_abs (moment g xs),
      he,sub_self,abs_zero]
    exact (even_two_mul t).pow_nonneg _
  apply raise_even he.le
  linarith only [differing_four (c := c) xs hn he,h xs]

theorem Close.unit_four (h : Close f g 1 (2*k) (2*δ)) (hn : 2 ≤ n) (he : δ ≤ 1) :
    Magnitude.Same f g (2*k) := by
  intro xs
  have hi (u v : BooleanFunction n) (hh : Close u v 1 (2*k) (2*δ)) :
      |moment u xs| ≤ |moment v xs| := by
    by_contra! hx
    have h₁ := differing_four (c := 0) xs hn hx
    rw [pow_zero,mul_one] at h₁
    linarith only [h₁,hh xs,he]
  exact le_antisymm (hi f g h) (hi g f h.symm)

end Coherent.Cycles

end QGCT.Masking
