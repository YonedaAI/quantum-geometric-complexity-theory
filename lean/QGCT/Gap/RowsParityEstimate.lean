module

public import QGCT.Gap.RowsParity
public import QGCT.Gap.RowsEstimate

/-!
# The deterministic term under the same block choices as the average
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
variable {N : ℕ}

theorem deterministic {m k w a c : ℝ}
    (ha : 576 ≤ a) (hk : k = 4*a) (hw : 0 ≤ w) (hl : k*w ≤ m) (hu : m ≤ k*(w+2))
    (hc : a*(3/2*(w+2)^2-c) ≤ 1/8*w^2) (hc' : c ≤ 3/2*w^2) :
    (3/2-1/a)*m^2 ≤ k*(k-1)*c := by
  have ha' : 0 < a := by linarith only [ha]
  have hk' : 0 ≤ k := by linarith only [ha,hk]
  have hz := (mul_nonneg hk' hw).trans hl
  have h₁ : (k*w)^2 ≤ m^2 := pow_le_pow_left₀ (mul_nonneg hk' hw) hl _
  have h₂ : m^2 ≤ (k*(w+2))^2 := pow_le_pow_left₀ hz hu _
  have h₃ : a*(3/2*m^2-k^2*c) ≤ 1/8*m^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha'.le,
      mul_le_mul_of_nonneg_left hc (sq_nonneg k)]
  have h₄ : a*k*c ≤ 3/8*m^2 := by
    have he : a*k = k^2/4 := by rw [hk]; ring
    rw [he]
    linarith only [h₁,mul_le_mul_of_nonneg_left hc' (sq_nonneg k)]
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc,mul_sub,mul_one_div_cancel (ne_of_gt ha')]
  linarith only [h₃,h₄,sq_nonneg m]

theorem deterministic_loss {a : ℕ} (ha : (576:ℝ) ≤ a) (hq : (a:ℝ)^2 ≤ 9*q) :
    (a:ℝ)*(3/2*((block q:ℝ)+2)^2-(6*q^2+7*q)) ≤ 1/8*(block q:ℝ)^2 := by
  have hh := large ha hq
  have h₁ : 54 ≤ (q:ℝ) := by linarith only [hh,ha]
  have h₂ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have h₃ : (0:ℝ) ≤ q := Nat.cast_nonneg _
  unfold block
  push_cast
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ h₂,mul_le_mul_of_nonneg_right hh h₃,
    sq_nonneg (q:ℝ)]

theorem common {a : ℕ} (ha : 576 ≤ a) (hm : a^3 ≤ m) :
    ∃ k q, 2 ≤ k ∧ k*block q ≤ m ∧
      (11/8-1/(a:ℝ))*(m:ℝ)^2 ≤ lower m k q ∧
      (3/2-1/(a:ℝ))*(m:ℝ)^2 ≤ total 1 m k q := by
  obtain ⟨q,hl,hu,hq⟩ := parameters ha hm
  have ha' : (576:ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (a:ℝ)^2 ≤ 9*q := by exact_mod_cast hq
  have hw : (128:ℝ)*a ≤ block q := by
    unfold block
    push_cast
    linarith only [large ha' hq']
  have hk : 2 ≤ 4*a := by omega
  have hp : (1:ℝ) ≤ residue m (4*a) q := by exact_mod_cast residue_pos hk hl
  refine ⟨4*a,q,hk,hl,?_,?_⟩
  · apply le_trans _ (le_add_of_nonneg_left (sub_nonneg.mpr hp))
    apply estimate ha' _ hw (by exact_mod_cast hl) (by exact_mod_cast hu) (yield_loss ha' hq')
    push_cast
    rfl
  rw [total_one]
  apply le_trans _ (le_add_of_nonneg_left (sub_nonneg.mpr hp))
  apply deterministic ha' _ (Nat.cast_nonneg _) (by exact_mod_cast hl) (by exact_mod_cast hu)
    (deterministic_loss ha' hq')
  · unfold block
    push_cast
    linarith only [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  push_cast
  rfl

end QGCT.Gap.Slices.Cut.Rows
