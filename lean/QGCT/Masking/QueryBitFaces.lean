module

public import QGCT.Masking.QueryBitPack
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Large coordinate faces in the expensive part of the price spectrum

Assign all labels on a disjoint packing. Keep an arbitrary set S of
coordinates free. Even adversarial values on S cannot depress the
average correlation below the bound from the balanced packing. The
even-power mean inequality then forces a high price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Binary

variable {n m t q : ℕ} {z : Fin m → BitString n} {R : Finset (BitString n)} {α : ℝ}

def template (z : Fin m → BitString n) (R : Finset (BitString n))
    (u : BooleanFunction n) : BooleanFunction n := fun x =>
  decide (∃ a ∈ R, ∃ i, shift a (z i) = x ∧ u (z i) = true)

theorem Packed.template_at (hp : Packed z R) (u : BooleanFunction n)
    {a : BitString n} (ha : a ∈ R) (i : Fin m) :
    template z R u (shift a (z i)) = u (z i) := by
  apply Bool.eq_iff_iff.mpr
  rw [template,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,j,he,hj⟩
    rw [hp _ hb _ ha _ _ he] at he
    exact (congrArg u ((Rigidity.translate a).injective he)).symm.trans hj
  exact fun h => ⟨a,ha,i,rfl,h⟩

theorem Packed.score (hp : Packed z R) {S : Finset (BitString n)}
    (u g : BooleanFunction n) (hg : ∀ x ∉ S, g x = template z R u x)
    (a : BitString n) (ha : a ∈ R) :
    ∑ i, polarity S (shift a (z i)) ≤ correlation u z g a := by
  apply sum_le_sum
  intro i _
  by_cases h : shift a (z i) ∈ S
  · rw [polarity,ite_eq_left h,sign_score]
    split <;> norm_num
  rw [polarity,ite_eq_right h,hg _ h,hp.template_at u ha,sign_self]

theorem power_bound (hr : 0 < #R) {c : BitString n → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hc : #R * b ≤ ∑ a ∈ R, c a) :
    #R * b^(2*t) ≤ ∑ a ∈ R, c a^(2*t) := by
  have hp : (0:ℝ) < #R := by positivity
  have hw : ∑ _ ∈ R, (#R:ℝ)⁻¹ = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have he := Real.pow_arith_mean_le_arith_mean_pow_of_even R
    (fun _ => (#R:ℝ)⁻¹) c (by intros; positivity) hw (even_two_mul t)
  rw [← mul_sum,← mul_sum] at he
  exact (le_inv_mul_iff₀ hp).mp
    ((pow_le_pow_left₀ hb ((le_inv_mul_iff₀ hp).mpr hc) _).trans he)

theorem high_of_sum (u g : BooleanFunction n) (z : Fin m → BitString n) (hm : 0 < m)
    (ha : 0 ≤ α) (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) (hr : 2^n ≤ #R*m^2)
    (hu : #R*(α*m) ≤ ∑ a ∈ R, |correlation u z g a|) : ¬ (labelled u z).Below g t := by
  have hr' : (2:ℝ)^n ≤ (#R:ℝ)*m^2 := by exact_mod_cast hr
  have h₀ : 0 < #R := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hr
    exact (Nat.pow_pos (by decide : 0 < 2)).not_ge hr
  have hv : 1 ≤ 2*(#R:ℝ)*α^(2*t) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (m:ℝ)^2)
    rw [one_mul]
    exact ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr'
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq (by ring))
  rw [Probe.Below,labelled_gain,not_lt]
  have hw := power_bound (t := t) h₀ (by positivity) hu
  simp only [(even_two_mul t).pow_abs] at hw
  have hw' : (#R:ℝ) * (α*m)^(2*t) ≤ Moments.response t u z g :=
    hw.trans (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun a _ _ => (even_two_mul t).pow_nonneg (correlation u z g a)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 2))
  exact (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ (m:ℝ)^(2*t)) hv).trans_eq (by rw [mul_pow]; ring)

/-- A free set of size q occupies at most (1−α)/2 of the table.
The loss from a disjoint packing is paid for by its many copies. -/
theorem high_faces (u : BooleanFunction n) (z : Fin m → BitString n)
    (hm : 0 < m) (ha : 0 ≤ α) (hq : 2*(q:ℝ) + α*2^n ≤ 2^n)
    (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    Faces (fun g => ¬ (labelled u z).Below g t) q := by
  intro S hs
  obtain ⟨R,hp,hr,hh⟩ := balanced_pack z hm S
  refine ⟨template z R u,fun g hg => ?_⟩
  have hu : #R*(α*m) ≤ ∑ a ∈ R, correlation u z g a := by
    apply le_trans _ (sum_le_sum (hp.score u g hg))
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
    apply le_trans _ hh
    have hv : α*2^n ≤ (2:ℝ)^n - 2*#S := by
      linarith only [hq,(Nat.cast_le (α := ℝ)).mpr hs]
    exact (show 2^n * (#R*(α*m)) = (#R:ℝ)*m*(α*2^n) by ring).le.trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  exact high_of_sum u g z hm ha ht hr (hu.trans (sum_le_sum fun _ _ => le_abs_self _))

end Coherent.Binary

end QGCT.Masking
