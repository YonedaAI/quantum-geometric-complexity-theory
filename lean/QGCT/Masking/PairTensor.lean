module

public import QGCT.Masking.Differences

/-!
# From pair displacement counts to translated tensors

A pair measurement depends only on its displacement. At fixed weight
the unnormalized second moment is affine in the pair count with slope
four. For odd weight, matching all displacements forces translation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

variable {n : ℕ} {f g : BooleanFunction n}

def pairMeasurement (f : BooleanFunction n) (v : BitString n) : ℝ :=
  moment f ![origin n,v]

theorem zpair (f : BooleanFunction n) (v : BitString n) :
    ∑ x, zs (f x) * zs (f (shift v x)) =
      (2 : ℤ)^n - 4*Phase.count f + 4*pairCount f v := by
  have hb (a b : Bool) : zs a * zs b =
      zs a + zs b - 1 + 4 * (if a = true ∧ b = true then 1 else 0) := by
    cases a <;> cases b <;> decide
  have he : ∑ x, zs (f (shift v x)) = ∑ x, zs (f x) :=
    Fintype.sum_equiv (translate v) _ _ fun _ => rfl
  simp only [hb,sum_add_distrib,sum_sub_distrib,he,sign_sum,← mul_sum,sum_boole,
    sum_const,card_univ,nsmul_eq_mul,mul_one,pairCount,BitString,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  push_cast
  ring

theorem zmoment_two (f : BooleanFunction n) (xs : Fin 2 → BitString n) :
    zmoment f xs =
      (2 : ℤ)^n - 4*Phase.count f + 4*pairCount f (shift (xs 0) (xs 1)) := by
  rw [← zpair,zmoment]
  apply Fintype.sum_equiv (translate (xs 0))
  intro a
  have he : shift (shift (xs 0) (xs 1)) (shift (xs 0) a) = shift a (xs 1) := by
    funext i
    simp [shift,Bool.xor_left_comm,Bool.xor_comm]
  rw [Fin.prod_univ_two,translate_apply,he,shift_comm a (xs 0)]

theorem zmoment_one (f : BooleanFunction n) (xs : Fin 1 → BitString n) :
    zmoment f xs = (2 : ℤ)^n - 2*Phase.count f := by
  rw [← sign_sum,zmoment]
  apply Fintype.sum_equiv (translate (xs 0))
  intro a
  rw [Fin.prod_univ_one,translate_apply,shift_comm]

theorem pairMeasurement_eq (f : BooleanFunction n) (v : BitString n) :
    pairMeasurement f v = (2 : ℝ)^n - 4*Phase.count f + 4*pairCount f v := by
  rw [pairMeasurement,← zmoment_cast,zmoment_two]
  simp

theorem agreement_of_pairCount (hc : ∀ v, pairCount f v = pairCount g v) :
    Agreement f g 2 := by
  have hw : Phase.count f = Phase.count g := by simpa using hc (origin n)
  intro ℓ hl xs
  rw [← zmoment_cast,← zmoment_cast]
  rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by omega) with rfl|rfl|rfl
  · simp [zmoment]
  · rw [zmoment_one,zmoment_one,hw]
  · rw [zmoment_two,zmoment_two,hw,hc]

theorem Agreement.pairCount_eq (h : Agreement f g 2) (v : BitString n) :
    pairCount f v = pairCount g v := by
  have he : pairMeasurement f v = pairMeasurement g v := h _ le_rfl _
  rw [pairMeasurement_eq,pairMeasurement_eq,h.count_eq (by decide)] at he
  exact Nat.cast_injective (R := ℝ) (by linarith only [he])

theorem pairCount_iff_translation (ho : Odd (Phase.count f)) :
    (∀ v, pairCount f v = pairCount g v) ↔ IsTranslate f g := by
  have hh : ¬ CountRange n 2 (Phase.count f) := by
    intro he
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he.1)
  rw [← fixed_count_rigidity (by decide : 1 ≤ 2) hh]
  exact ⟨agreement_of_pairCount,Agreement.pairCount_eq⟩

end QGCT.Masking
