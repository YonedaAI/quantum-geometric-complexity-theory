module

public import QGCT.Masking.QueryDenseScore

/-!
# Edit incidence under independent XOR rows

Each row receives at most c times the original number of edits.
Averaged over the shifts it receives at least the original number
if at most half of the original table was edited and c is positive.
The average is computed through a power of the original bias.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

open Cycles (row row_sign)

variable {n c : ℕ} {f g : BooleanFunction n}

theorem raw_near (u f g : BooleanFunction n) :
    |raw u f - raw u g| ≤ 2*edits f g := by
  have he (x) : |sign (u x) * sign (f x) - sign (u x) * sign (g x)| ≤
      2*(if f x ≠ g x then 1 else 0) := by
    cases u x <;> cases f x <;> cases g x <;> norm_num [sign]
  rw [raw,raw,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun x _ => he x).trans
  rw [← mul_sum,sum_boole,edits]

theorem row_edits (f g : BooleanFunction n) (a : Tuples n c) :
    edits (row f c a) (row g c a) ≤ c*edits f g := by
  let W := univ.filter fun x => f x ≠ g x
  let D := univ.biUnion fun i => W.image (shift (a i))
  have he : univ.filter (fun x => row f c a x ≠ row g c a x) ⊆ D := by
    intro x hx
    by_contra h
    apply (mem_filter.mp hx).2
    have hh (i : Fin c) : translates f (a i) x = translates g (a i) x := by
      by_contra h'
      exact h (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
        ⟨shift (a i) x,mem_filter.mpr ⟨mem_univ _,h'⟩,shift_twice _ _⟩⟩)
    have hu := row_sign f a x
    simp only [hh,← row_sign] at hu
    cases hv : row f c a x <;> cases hw : row g c a x <;> first | rfl | norm_num [hv,hw,sign] at hu
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun i _ => card_image_le (s := W) (f := shift (a i))).trans
  simp [edits,W]

theorem mean_raw (f g : BooleanFunction n) (c : ℕ) :
    ∑ a : Tuples n c, raw (row f c a) (row g c a) = 2^n * raw f g ^ c := by
  have he (x : BitString n) :
      ∑ a : BitString n, sign (translates f a x) * sign (translates g a x) = raw f g :=
    Fintype.sum_equiv (Rigidity.translate x) _ _ (by
      intro i
      simp only [Rigidity.translate_apply,translates,shift_comm i x])
  have hh (x : BitString n) :
      ∑ a : Tuples n c, sign (row f c a x) * sign (row g c a x) = raw f g ^ c := by
    simp only [row_sign,← prod_mul_distrib]
    simpa only [he,prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin c) (a : BitString n) =>
        sign (translates f a x) * sign (translates g a x))).symm
  unfold raw
  rw [sum_comm]
  simp only [hh,sum_const,card_univ,rows,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem mean_bias (f g : BooleanFunction n) (c : ℕ) :
    ∑ a : Tuples n c, bias (row f c a) (row g c a) = (2^n)^c * bias f g ^ c := by
  simp only [bias,← sum_div,mean_raw,div_pow]
  field_simp

theorem mean_edits (hc : 0 < c) (he : 2*edits f g ≤ 2^n) :
    ((2:ℝ)^n)^c * edits f g ≤ ∑ a : Tuples n c, (edits (row f c a) (row g c a):ℝ) := by
  have hp : 0 ≤ bias f g := by
    rw [bias_edits,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast he
  have hl : bias f g ≤ 1 := by rw [bias_edits]; exact sub_le_self _ (by positivity)
  have hh := (mean_bias f g c).le.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hp hl hc.ne') (by positivity))
  simp only [bias_edits,sum_sub_distrib,← sum_div,← mul_sum,sum_const,card_univ,Tuples,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one] at hh
  field_simp at hh
  linarith only [hh]

end Coherent.Dense

end QGCT.Masking
