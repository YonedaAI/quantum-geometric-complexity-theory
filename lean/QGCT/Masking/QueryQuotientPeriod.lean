module

public import QGCT.Masking.QueryQuotientMap
public import QGCT.Masking.NoisePairing

/-!
# Certification of a hidden quotient by extreme two-point moments

At inverse-table-size precision a common quotient for every derivative
of the challenger follows from a quotient of the reference. The
argument also covers even powers, where a sign is invisible.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

theorem Near.diff (h : Near f g c (d+d) ε) (x : BitString n) :
    Near (diff f x) (diff g x) c d ε := by
  intro xs
  rw [normalized,normalized,Noise.diff_moment,Noise.diff_moment]
  exact h _

theorem Near.axis (h : Near f g c (2*t) ε) (hk : 2*k ≤ t) (i : Fin n) :
    Near (Pairs.axis f i) (Pairs.axis g i) c (2*k) ε := by
  have hh := h.lower hk
  rw [two_mul] at hh
  exact hh.diff _

theorem uniform (F : BitString n → ℝ) (hF : ∀ x, |F x| = 1)
    (he : (2:ℝ)^n ≤ |∑ x, F x|) (x y : BitString n) : F x = F y := by
  have hm (G : BitString n → ℝ) (hg : ∀ z, |G z| = 1) (hh : (2:ℝ)^n ≤ ∑ z, G z) :
      G x = G y := by
    have hl (z) (_ : z ∈ (univ : Finset (BitString n))) : G z ≤ 1 :=
      (le_abs_self _).trans_eq (hg z)
    have hu := (sum_eq_sum_iff_of_le hl).mp
      (le_antisymm (sum_le_sum hl) (by simpa [rows] using hh))
    exact (hu x (mem_univ _)).trans (hu y (mem_univ _)).symm
  rcases le_total 0 (∑ x, F x) with hh|hh
  · exact hm F hF (by rwa [abs_of_nonneg hh] at he)
  rw [abs_of_nonpos hh,← sum_neg_distrib] at he
  exact neg_injective (hm (fun z => -F z) (by simp [hF]) he)

theorem Near.extreme (h : Near f g (c+1) d ε) (he : ε * 2^n < 2)
    {xs : Fin d → BitString n} (hg : |moment g xs| = 2^n) : (2:ℝ)^n ≤ |moment f xs| := by
  by_contra! hl
  have hu := Cycles.differing (c := c) xs (hl.trans_eq hg.symm)
  rw [hg,abs_sub_comm] at hu
  have hh := hu.trans ((near_iff.mp h) _)
  rw [pow_succ,mul_comm _ ((2:ℝ)^n),← mul_assoc] at hh
  exact he.not_ge ((mul_le_mul_iff_of_pos_right (by positivity)).mp hh)

theorem Near.extreme_even (h : Near f g (c+1) (2*d) ε) (hn : 2 ≤ n) (he : ε * 2^n < 4)
    {xs : Fin (2*d) → BitString n} (hg : |moment g xs| = 2^n) : (2:ℝ)^n ≤ |moment f xs| := by
  by_contra! hl
  have hu := Cycles.differing_four (c := c) xs hn (hl.trans_eq hg.symm)
  rw [hg,abs_sub_comm] at hu
  have hh := hu.trans ((near_iff.mp h) _)
  rw [pow_succ,mul_comm _ ((2:ℝ)^n),← mul_assoc] at hh
  exact he.not_ge ((mul_le_mul_iff_of_pos_right (by positivity)).mp hh)

def Allows (n : ℕ) (ε : ℝ) := ε * 2^n < 2 ∨ 2 ≤ n ∧ ε * 2^n < 4

theorem Near.fixed (h : Near f g (c+1) (2*t) ε) (ht : 0 < t) (he : Allows n ε)
    {P : Chart n m} (hg : P.Fixed g) (v : BitString n) : P.Fixed (Noise.diff f v) := by
  intro x y hxy
  have hw : Near f g (c+1) 2 ε := h.lower (k := 1) ht
  have hu : |moment g ![x,y]| = 2^n := by
    have hs (a) : sign (g (shift a x)) * sign (g (shift a y)) = 1 := by
      rw [hg (shift a x) (shift a y) (by rw [P.down,P.down,hxy]),← sq]
      exact Mixed.sign_sq _
    simp [moment,Fin.prod_univ_two,hs]
  have ha : (2:ℝ)^n ≤ |moment f ![x,y]| := he.elim
    (fun hh => hw.extreme hh hu) (fun hh => hw.extreme_even (d := 1) hh.1 hh.2 hu)
  simp only [moment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ha
  have hb := uniform (fun a => sign (f (shift a x))*sign (f (shift a y)))
    (by simp [abs_mul,sign_abs]) ha (origin n) v
  rw [shift_origin,shift_origin] at hb
  simp only [Noise.diff,combine,translates]
  revert hb
  generalize f x = a
  generalize f y = b
  generalize f (shift v x) = c
  generalize f (shift v y) = d
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign]

end Coherent.Quotients

end QGCT.Masking
