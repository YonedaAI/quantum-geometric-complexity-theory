module

public import QGCT.Masking.QueryVectorPanelScale

/-!
# Calibrating the unchanged fraction for a one-sided rank bound
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

open Tilt
variable {t u c z r h : ℕ}

structure Calibrated (j t u : ℕ) : Prop where
  wide : 2 ≤ j
  symbols : 2^j*t = span t u*(t+1)

theorem calibrate (h : ℕ) (hj : 3*h+2 ≤ j) :
    Calibrated j (2^h-1) ((2^h-1)*2^(j-(3*h+2))) := by
  refine ⟨by omega,?_⟩
  have hp : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  rw [span,Nat.sub_add_cancel hp]
  have hh : (2^h)^3 * 4 * 2^(j-(3*h+2)) = 2^j := by
    rw [← pow_mul,mul_comm h,show 4=(2:ℕ)^2 by decide,← pow_add,← pow_add,
      Nat.add_sub_of_le hj]
  nth_rw 1 [← hh]
  ring

theorem Calibrated.fits (H : Calibrated j t u) : span t u ≤ 2^j := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<t+1 by omega)
  rw [← H.symbols]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Calibrated.ratio (H : Calibrated j t u) :
    2 * radius t u * (t+1)^2 = 2^j * t^2 := by
  rw [pow_two t,← mul_assoc (2^j),H.symbols,radius,span]
  ring

theorem Calibrated.aperture (H : Calibrated j t u) :
    2 * (span t u - radius t u) ≤ 2^j := by
  have he : 2 * (span t u - radius t u) * (t+1)^2 = 2^j*t*(t+2) := by
    rw [H.symbols]
    have h := Nat.sub_add_cancel (radius_le t u)
    have hx := congrArg (fun w => 2*w*(t+1)^2) h
    unfold span radius at *
    linarith only [hx]
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<(t+1)^2 by positivity)
  rw [he, mul_assoc (2^j)]
  apply Nat.mul_le_mul_left
  nlinarith

theorem Calibrated.lower (H : Calibrated j t u) :
    1 - 2/((t:ℝ)+1) ≤ 2*((2^w*(radius t u + 1):ℕ):ℝ)/(2:ℝ)^(w+j) := by
  have hx : 2*(radius t u:ℝ)*((t:ℝ)+1)^2 = (2:ℝ)^j*t^2 := by exact_mod_cast H.ratio
  push_cast
  rw [pow_add]
  calc
    _ ≤ (t:ℝ)^2/((t:ℝ)+1)^2 := by field_simp;linarith
    _ = 2*(2^w*(radius t u:ℝ))/(2^w*2^j) := by
      rw [← mul_div_mul_left _ _ (show (2:ℝ)^j≠0 by positivity),← hx]
      field_simp
    _ ≤ _ := by gcongr;linarith


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
