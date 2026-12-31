module

public import QGCT.Masking.NoiseOrbit

/-!
# Changing a small set of truth table values

The probability that any one of d queried positions hits the changed
set is at most d times its density. An even tensor comparison therefore
survives sparse edits to either table with an explicit loss.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k t : ℕ} {f g u : BooleanFunction n} {ε : ℝ}

theorem edits_le (f g : BooleanFunction n) : edits f g ≤ 2^n :=
  (card_le_univ _).trans (by simp [BitString])

theorem tv_edits (f g : BooleanFunction n) (d : ℕ) :
    TVClose f g d ((d:ℝ) * edits f g / 2^n) := by
  intro S hs
  let E := univ.filter fun x => f x ≠ g x
  let D := S.biUnion (fun x => E.image (shift x))
  have hd : #D ≤ d * edits f g := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x _ => card_image_le (s := E) (f := shift x))).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  have hh : variation (translates f) (translates g) S ≤ 2 * (#D : ℤ) := by
    apply coupling (Equiv.refl _)
    intro a ha x hx
    by_contra he
    have ht : shift x (shift a x) = a := by rw [shift_comm a x,shift_twice]
    exact ha (mem_biUnion.mpr ⟨x,hx,mem_image.mpr
      ⟨shift a x,mem_filter.mpr ⟨mem_univ _,he⟩,ht⟩⟩)
  rw [tv,div_le_iff₀ (by positivity : (0:ℝ) < 2 * 2^n)]
  have he : (d:ℝ) * edits f g / 2^n * (2 * 2^n) = 2 * (d * (edits f g:ℝ)) := by
    field_simp
  rw [he]
  exact_mod_cast (hh.trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hd) (by decide)))

theorem even_edits (f g : BooleanFunction n) (k : ℕ) :
    EvenClose f g k (4 * (k:ℝ) * edits f g / 2^n) := by
  have he : 4 * (k:ℝ) * edits f g / 2^n = 2 * (((2*k:ℕ):ℝ) * edits f g / 2^n) := by
    push_cast
    ring
  rw [he]
  exact (tv_edits f g (2*k)).entries _ le_rfl

theorem EvenClose.truncate (h : EvenClose f g k ε) (ht : t ≤ k) :
    EvenClose f g t ε := by
  intro xs
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  simpa only [Int.cast_sub,Rigidity.zmoment_cast] using
    h.lower (by omega) (even_two_mul t) xs

theorem EvenClose.change (h : EvenClose f g k ε) (u : BooleanFunction n) :
    EvenClose f u k (ε + 4 * (k:ℝ) * edits g u / 2^n) := by
  intro xs
  apply le_trans _ (add_le_add (h xs) (even_edits g u k xs))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) (by positivity)

end Noise

end QGCT.Masking
