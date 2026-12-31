module

public import QGCT.Gap.TourTail

/-!
# A uniform gain for one block in round d

The lower estimate depends only on the guaranteed minimum block
size. In the first two thirds of the rounds the number of fresh
positions controls the bonus. In the remaining third the quota
is the limiting quantity.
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

theorem premium_floor {x : ℝ} {n b : ℕ} (hx : 1 ≤ x) (hn : x ≤ (n:ℝ))
    (hb : x ≤ 2*(b:ℝ)) :
    x/2-Real.sqrt x/4 ≤ premium n b := by
  have h₁ : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by simpa using hx)
  have h₂ : (n:ℝ)-x ≥ 0 := sub_nonneg.mpr hn
  have h₃ : 2*(b:ℝ)-x ≥ 0 := sub_nonneg.mpr hb
  have h₄ : Real.sqrt (variance n b) ≤ (n:ℝ)+2*b-2*x+Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith only [h₁,h₂,h₃]
    unfold variance
    nlinarith only [Real.sq_sqrt (show 0 ≤ x by linarith only [hx]),h₂,
      mul_nonneg h₂ h₃,mul_nonneg h₂ (sub_nonneg.mpr h₁),mul_nonneg h₃ (Real.sqrt_nonneg x)]
  unfold premium
  linarith only [h₄]

/-- Minimum number of vertices of each color. -/
def width (q : ℕ) := 6*q + 4

def Wide (C : Fin m → Fin k) (q : ℕ) :=
  ∀ g, width q ≤ (part C univ g).card

def cutoff (q d : ℕ) : ℝ :=
  if d < 2*q then 6*(q:ℝ)-d else 12*(q:ℝ)-4*d-2

def bonus (q d : ℕ) : ℝ := 6*(q:ℝ)+3-d+cutoff q d/2-Real.sqrt (6*q)/4

theorem Wide.space (h : Wide C q) (hh : ∀ g, (part C H g).card ≤ 3*q) : Space C H := by
  intro g
  specialize h g
  specialize hh g
  unfold width at h
  have hc := fresh_card C H g
  omega

theorem Wide.rate (h : Wide C q) (hd : d < 3*q) (hh : ∀ g, (part C H g).card ≤ d+1) :
    Rate C H (bonus q d) := by
  intro g
  specialize h g
  specialize hh g
  unfold width at h
  have hc := fresh_card C H g
  have hn : (6:ℝ)*q+3 ≤ (fresh C H g).card + (d:ℝ) := by
    exact_mod_cast (show 6*q+3 ≤ (fresh C H g).card+d by omega)
  have hb : (12:ℝ)*q ≤ 2*(quota C H g:ℝ)+4*d+2 := by
    exact_mod_cast (show 12*q ≤ 2*quota C H g+4*d+2 by unfold quota; omega)
  have hd' : (d:ℝ)+1 ≤ 3*q := by exact_mod_cast hd
  have hc' : 1 ≤ cutoff q d ∧ cutoff q d ≤ (fresh C H g).card ∧
      cutoff q d ≤ 2*(quota C H g:ℝ) ∧ cutoff q d ≤ 6*q := by
    unfold cutoff
    split
    · rename_i hd₂
      have hh' : (d:ℝ)+1 ≤ 2*q := by exact_mod_cast hd₂
      have hz : (0:ℝ) ≤ d := Nat.cast_nonneg _
      constructor
      · linarith only [hh',hz]
      exact ⟨by linarith only [hn],by linarith only [hb,hh'],by linarith only [hz]⟩
    rename_i hd₂
    have hh' : 2*(q:ℝ) ≤ d := by exact_mod_cast le_of_not_gt hd₂
    have hz : (0:ℝ) ≤ d := Nat.cast_nonneg _
    exact ⟨by linarith only [hd'],by linarith only [hn,hh'],
      by linarith only [hb],by linarith only [hh',hz]⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc'
  have hp := premium_floor h₁ h₂ h₃
  unfold bonus
  linarith only [hp,Real.sqrt_le_sqrt h₄,hn]

end QGCT.Gap.Slices.Cut.Tour
