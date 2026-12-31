module

public import QGCT.Masking.QueryResponse
public import QGCT.Masking.NoiseLowCost

/-!
# A finite simultaneous separation alternative with amplified readout

Adjoining the linear parities to a comparison class costs only linear
circuit size per function. Against any class already containing them,
the signed row list in the separation alternative automatically meets
the contraction hypothesis for coherent amplification.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch

namespace Coherent.Amplifier

open Rigidity

variable {n m B q t s : ℕ}

def character (w : BitString n) : BooleanFunction n := fun a => decide (chi w a = -1)

theorem character_zs (w a : BitString n) : zs (character w a) = chi w a := by
  have hh := sq_eq_one_iff.mp (chi_sq w a)
  rcases hh with h|h <;> simp [character,h]

theorem character_sign (w a : BitString n) : sign (character w a) = (chi w a:ℝ) := by
  rw [← zs_cast,character_zs]

theorem character_add (w a b : BitString n) :
    character w (shift a b) = (character w a ^^ character w b) := by
  apply zs_injective
  rw [zs_xor,character_zs,character_zs,character_zs,chi_shift]

theorem character_low (w : BitString n) : Noise.Low 2 (character w) := by
  intro a b x
  simp only [Noise.diff,Noise.combine,translates,character_add]
  cases character w a <;> cases character w b <;> cases character w x <;> decide

theorem character_small (hs : 6*(n+1) ≤ s) (w : BitString n) : Small s (character w) := by
  have hh := (character_low w).size
  unfold Moments.Small
  rw [pow_one] at hh
  omega

theorem character_cheap (hs : 6*(n+1) ≤ s) (w : BitString n) : Cheap s (character w) :=
  (maximum_complexity _).trans (Nat.cast_le.mpr (character_small hs w))

def Valid (H : BooleanFunction n → Prop) := ∀ w, H (character w)

theorem multiplier_bound {H : BooleanFunction n → Prop} {f : BooleanFunction n}
    {z : Fin m → BitString n} (hm : 0 < m) (hH : Valid H)
    (hz : ∀ c : Candidate H, (B:ℝ) * ∑ i, score f (z i) c < m) :
    Bounded B f z := by
  intro w
  have hx := too_small z hz (hH w) (origin n)
  simp only [correlation,shift_origin,character_sign] at hx
  rw [multiplier,div_mul_eq_mul_div,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg B),
    (show |(m:ℝ)| = (m:ℝ) by exact abs_of_pos (by positivity)),div_le_iff₀ (by positivity : (0:ℝ)<m),one_mul]
  exact hx.le

def Witness (B t m : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, Bounded B f z ∧
    ∀ g, H g → 2 * Moments.response t f z g < (m:ℝ)^(2*t)

theorem alternative {H : BooleanFunction n → Prop} [Fintype {g // H g}]
    (hc : Fintype.card {g // H g} ≤ 2^q) (hH : Valid H)
    (hB : 0 < B) (hr : Resolves n B t) (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Witness B t (tests n B q) f H := by
  have hA (x : BitString n) (c : Candidate H) : |score f x c| ≤ 1 := by
    simp [Moments.score,abs_mul,sign_abs]
  rcases Game.alternative hA hB (rows n).le (candidate_bound hc) with ⟨v,hv⟩|⟨z,hz⟩
  · exact Or.inl ⟨v,correct v hv⟩
  have hm : 0 < tests n B q := by unfold tests Game.samples; positivity
  exact Or.inr ⟨z,multiplier_bound hm hH hz,fun _ hg => contrast hr hB (too_small z hz hg)⟩

end Coherent.Amplifier

end QGCT.Masking
