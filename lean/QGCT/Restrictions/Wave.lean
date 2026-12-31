module

public import QGCT.Restrictions.Scales

/-!
# Normalizing the Walsh expansion as a probability distribution
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

open Masking.Coherent.Binary

def wave (w x : BitString n) : ℝ := chi w x

theorem wave_shift (w σ x : BitString n) :
    wave w (shift σ x) = wave w σ * wave w x := by
  simp only [wave,chi_shift,Int.cast_mul]

theorem wave_sq (w x : BitString n) : wave w x ^ 2 = 1 := by
  unfold wave
  exact_mod_cast chi_sq w x

def transformSum (a : BitString n → ℝ) (x : BitString n) := ∑ w, a w * wave w x

def amp (f : BooleanFunction n) (w : BitString n) :=
  transform (fun x => sign (f x)) w / (2:ℝ)^n

theorem amplitude (a : BitString n → ℝ) :
    (cube n).mean (fun σ => (transformSum a σ)^2) = ∑ w, (a w)^2 := by
  have he := parseval a
  have hu (σ : BitString n) : transformSum a σ = transform a σ := by
    simp only [transformSum,wave,transform,fun w => chi_comm σ w]
  simp only [hu,cube_mean]
  rw [div_eq_iff (by positivity),mul_comm]
  exact he

theorem inverse_wave (f : BooleanFunction n) (x : BitString n) :
    transformSum (amp f) x = sign (f x) := by
  simp only [transformSum,amp,wave,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff (by positivity),mul_comm (sign _)]
  exact inverse (fun y => sign (f y)) x

theorem amp_total (f : BooleanFunction n) : ∑ w, (amp f w)^2 = 1 := by
  have hs (x : BitString n) : sign (f x)^2 = 1 := by rw [sq,sign_self]
  rw [← amplitude]
  simp only [inverse_wave,hs,Law.const]

def spectrum (f : BooleanFunction n) : Law (BitString n) :=
  ⟨fun w => (amp f w)^2,fun _ => sq_nonneg _,amp_total f⟩

theorem moved (f : BooleanFunction n) (σ x : BitString n) :
    sign (f (shift σ x)) = ∑ w, (amp f w * wave w x) * wave w σ := by
  rw [← inverse_wave,transformSum]
  exact sum_congr rfl fun w _ => by rw [wave_shift]; ring

end QGCT.Restrictions
