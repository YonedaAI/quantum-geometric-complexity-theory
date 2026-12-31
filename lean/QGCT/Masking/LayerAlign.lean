module

public import QGCT.Masking.LayerDivisibility
public import QGCT.Masking.NoiseDegree

/-!
# Simultaneous alignment modulo 2^(d+1)

Joint agreement through order d implies congruence of the entire
unnormalized Walsh transform of the sign after one common translation.
Outside spectral multiples of 2^d the equality is exact.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Rigidity

variable {n d : ℕ} {f g : BooleanFunction n}

def fine (d : ℕ) (f : BooleanFunction n) :=
  (spectrum f).filter (fun w => ¬(2:ℤ)^d ∣ coeff f w)

theorem fine_realizes (hd : 2 ≤ d) (h : Agreement f g d) :
    (plainSystem f g).Realizes (fine d f) := by
  by_contra hn
  obtain ⟨S,hS⟩ := (plainSystem f g).exists_minimal _ hn
  have hs : S ⊆ spectrum f := hS.1.trans (filter_subset _ _)
  have hl := plain_long hd h S hs hS.2.1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
  have hb (i) (hi : i ∈ spectrum f)
      (hu : ¬(2:ℤ)^(d+1) ∣ corr (plainSystem f g).Y (plainSign f g) i) :
      i ∈ fine d f := by
    rw [plain_corr hd h,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hu
    exact mem_filter.mpr ⟨hi,hu⟩
  have hh := hS.modular (H := plainSign f g) hl (fun x => selector_sq f g (embed x))
    (by positivity : (2:ℤ)^n ≠ 0) (plain_expansion hd h) hb hw
  rw [plain_corr hd h,pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)] at hh
  exact (mem_filter.mp (hS.1 hw)).2 hh

theorem fine_align (hd : 2 ≤ d) (h : Agreement f g d) :
    ∃ a : BitString n, ∀ w, ¬(2:ℤ)^d ∣ coeff f w →
      coeff f w = coeff (translates g a) w := by
  obtain ⟨⟨a,t⟩,ht,hy⟩ := fine_realizes hd h
  have he : t = true := zs_injective (ht.trans zs_true.symm)
  subst t
  refine ⟨a,fun w hw => ?_⟩
  have hs : w ∈ spectrum f := (mem_spectrum _ _).mpr (by
    intro hz; rw [hz] at hw; exact hw (dvd_zero _))
  have hu : chi w a * zs (toggle f g w) = 1 := by
    simpa [plainSystem,embed,system,lifted] using hy w (mem_filter.mpr ⟨hs,hw⟩)
  have hx : coeff (translates g a) w = coeff g w * chi w a := coeff_translate g w a
  rw [hx,coeff_toggle (by decide : 0 < 1) (agreement_square hd h),
    mul_assoc,mul_comm (zs _),hu,mul_one]

theorem two_divides (u v : Bool) : (2:ℤ) ∣ zs u - zs v := by decide +revert

theorem coeff_two (f g : BooleanFunction n) (w : BitString n) :
    (2:ℤ) ∣ coeff f w - coeff g w := by
  rw [coeff,coeff,← sum_sub_distrib]
  exact dvd_sum fun x _ => by rw [← sub_mul];exact dvd_mul_of_dvd_left (two_divides _ _) _

theorem coeff_four (h : Agreement f g 1) (w : BitString n) :
    (4:ℤ) ∣ coeff f w - coeff g w := by
  have hh := all_coeff_product h (le_refl 1) (fun _ => origin n)
    (by intro; simp [origin,chi])
  have hz : ∑ x, zs (f x) = ∑ x, zs (g x) := by
    simpa [coeff,origin,chi] using hh
  have he : coeff f w - coeff g w = ∑ x, (zs (f x) - zs (g x)) * (chi w x - 1) := by
    simp only [coeff,mul_sub,mul_one,sub_mul,sum_sub_distrib,hz,sub_self,sub_zero]
  rw [he]
  apply dvd_sum
  intro x _
  have ht : (2:ℤ) ∣ chi w x - 1 := by
    rcases sq_eq_one_iff.mp (chi_sq w x) with ha|ha <;> rw [ha] <;> decide
  exact mul_dvd_mul (two_divides _ _) ht

theorem spectral_congruence (h : Agreement f g d) :
    ∃ a : BitString n, ∀ w, (2:ℤ)^(d+1) ∣ coeff f w - coeff (translates g a) w := by
  by_cases hd : 2 ≤ d
  · obtain ⟨a,ha⟩ := fine_align hd h
    refine ⟨a,fun w => ?_⟩
    by_cases hw : (2:ℤ)^d ∣ coeff f w
    · have he : coeff (translates g a) w = coeff f w * (zs (toggle f g w) * chi w a) := by
        change (∑ x, zs (g (shift a x)) * chi w x) = _
        rw [coeff_translate,coeff_toggle (by decide : 0 < 1) (agreement_square hd h),mul_assoc]
      have hs : (zs (toggle f g w) * chi w a)^2 = 1 := by simp [mul_pow]
      rw [he]
      rcases sq_eq_one_iff.mp hs with hu|hu
      · simp [hu]
      simp only [hu,mul_neg_one,sub_neg_eq_add,← mul_two,pow_succ]
      exact mul_dvd_mul_right hw _
    rw [ha w hw,sub_self];exact dvd_zero _
  refine ⟨origin n,fun w => ?_⟩
  have hh : translates g (origin n) = g := by funext; simp [translates]
  rw [hh]
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · exact coeff_two f g w
  exact coeff_four h w

end Rigidity

end QGCT.Masking
