module

public import QGCT.Gap.TourCount

/-!
# A quantitative four-thirds estimate

Choose four times the accuracy parameter as the number of blocks.
The largest admissible block width leaves fewer than six surplus
vertices per block on average.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {q d : ℕ} {J : Finset (Fin k)} {r : ℝ}

variable {a : ℕ}

theorem parameters (ha : 625 ≤ a) (hm : a^3 ≤ m) :
    ∃ q, (4*a)*width q ≤ m ∧ m ≤ (4*a)*(width q + 6) ∧ a^2 ≤ 25*q := by
  have hs : 625^2 ≤ a^2 := Nat.pow_le_pow_left ha _
  have hb : 16*a ≤ m := (by
    rw [show a^3 = a^2*a by ring]
    exact Nat.mul_le_mul_right _ (by omega) : 16*a ≤ a^3).trans hm
  let q := (m-16*a)/(24*a)
  have h₁ : 24*a*q ≤ m-16*a := Nat.mul_div_le _ _
  have h₂ : m-16*a < 24*a*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  have hl : 4*a*width q ≤ m := by
    rw [width,show 4*a*(6*q+4) = 24*a*q+16*a by ring]
    omega
  have hr : m ≤ 4*a*(width q+6) := by
    rw [width,show 4*a*(6*q+4+6) = 24*a*(q+1)+16*a by ring]
    omega
  have hh : a^2 ≤ 24*q+40 := by
    apply Nat.le_of_mul_le_mul_left (c := a) _ (by omega)
    rw [show a*(24*q+40) = 4*a*(width q+6) by unfold width; ring,← pow_succ']
    exact hm.trans hr
  exact ⟨q,hl,hr,by omega⟩

theorem width_large (ha : (625:ℝ) ≤ a) (hq : (a:ℝ)^2 ≤ 25*q) : 25*(a:ℝ) ≤ q := by
  nlinarith only [hq,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem coefficient_loss (ha : (625:ℝ) ≤ a) (hq : (a:ℝ)^2 ≤ 25*q) :
    (a:ℝ)*(4/3*(width q:ℝ)^2-coefficient q) ≤ 5/9*(width q:ℝ)^2 := by
  have h₁ := width_large ha hq
  have h₂ : (a:ℝ)*Real.sqrt (6*(q:ℝ)) ≤ 25*(q:ℝ)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      sq_nonneg (q:ℝ)]
  have hz : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have h₃ : 6 ≤ (q:ℝ) := by linarith only [h₁,ha]
  have h₄ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  unfold coefficient width
  push_cast
  linarith only [hz,h₄,mul_le_mul_of_nonneg_right h₃ h₄,
    mul_le_mul_of_nonneg_right h₂ hz,mul_le_mul_of_nonneg_right h₁ hz,sq_nonneg (q:ℝ)]

end QGCT.Gap.Slices.Cut.Tour
