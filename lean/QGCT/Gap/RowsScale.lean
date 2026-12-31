module

public import QGCT.Gap.RowsCount

/-!
# Choosing the row block width for an eleven-eighths bound
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}

variable {a : ℕ}

theorem parameters (ha : 576 ≤ a) (hm : a^3 ≤ m) :
    ∃ q, (4*a)*block q ≤ m ∧ m ≤ (4*a)*(block q + 2) ∧ a^2 ≤ 9*q := by
  have hs : 576^2 ≤ a^2 := Nat.pow_le_pow_left ha _
  have hb : 16*a ≤ m := (by
    rw [show a^3 = a^2*a by ring]
    exact Nat.mul_le_mul_right _ (by omega) : 16*a ≤ a^3).trans hm
  let q := (m-16*a)/(8*a)
  have h₁ : 8*a*q ≤ m-16*a := Nat.mul_div_le _ _
  have h₂ : m-16*a < 8*a*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  have hl : 4*a*block q ≤ m := by
    rw [block,show 4*a*(2*q+4) = 8*a*q+16*a by ring]
    omega
  have hr : m ≤ 4*a*(block q+2) := by
    rw [block,show 4*a*(2*q+4+2) = 8*a*(q+1)+16*a by ring]
    omega
  have hh : a^2 ≤ 8*q+24 := by
    apply Nat.le_of_mul_le_mul_left (c := a) _ (by omega)
    rw [show a*(8*q+24) = 4*a*(block q+2) by unfold block; ring,← pow_succ']
    exact hm.trans hr
  exact ⟨q,hl,hr,by omega⟩

theorem large (ha : (576:ℝ) ≤ a) (hq : (a:ℝ)^2 ≤ 9*q) : 64*(a:ℝ) ≤ q := by
  nlinarith only [hq,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem yield_loss (ha : (576:ℝ) ≤ a) (hq : (a:ℝ)^2 ≤ 9*q) :
    (a:ℝ)*(11/8*(block q:ℝ)^2-yieldPerPair q) ≤ 3/5*(block q:ℝ)^2 := by
  have h₁ := large ha hq
  have h₂ : (a:ℝ)*Real.sqrt (2*(q:ℝ)) ≤ 17*(q:ℝ)/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      sq_nonneg (q:ℝ)]
  have hz : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have h₃ : 44 ≤ (q:ℝ) := by linarith only [h₁,ha]
  have h₄ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  unfold yieldPerPair block
  push_cast
  linarith only [hz,h₄,mul_le_mul_of_nonneg_right h₃ h₄,
    mul_le_mul_of_nonneg_right h₂ hz,mul_le_mul_of_nonneg_right h₁ hz,sq_nonneg (q:ℝ)]

end QGCT.Gap.Slices.Cut.Rows
