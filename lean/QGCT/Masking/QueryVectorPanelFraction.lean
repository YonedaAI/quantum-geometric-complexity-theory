module

public import QGCT.Masking.QueryVectorPanelCalibration

/-!
# A relative bound at fixed and moderately growing induction indices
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

def deficit (n j w t d : ℕ) : ℝ :=
  2/((t:ℝ)+1) + ((d-1:ℕ):ℝ) * ((2:ℝ)^(w+j)/2^n)

theorem deficit_nonneg : 0 ≤ deficit n j w t d := by unfold deficit; positivity

theorem Calibrated.frac (H : Calibrated j t u) (ha : 2^(w+j) ≤ 2^n)
    (hz : (2^w*(radius t u+1))*d*(2^n-2^(w+j))^(d-1) ≤ 2*z) :
    (1-deficit n j w t d) * (d * (2:ℝ)^scale n j w d) ≤ z := by
  let X := 2*((2^w*(radius t u+1):ℕ):ℝ)/(2:ℝ)^(w+j)
  let x := (2:ℝ)^(w+j)/2^n
  let Y := (1-x)^(d-1)
  have hl : (2:ℝ)^(w+j) ≤ 2^n := by exact_mod_cast ha
  have hx : x≤1 := by unfold x;rw [div_le_iff₀ (by positivity),one_mul]; exact hl
  have hy : 0≤Y := pow_nonneg (sub_nonneg.mpr hx) _
  have hy' : Y≤1 := pow_le_one₀ (sub_nonneg.mpr hx) (sub_le_self _ (by unfold x; positivity))
  have h₁ := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) (d-1)
  rw [← sub_eq_add_neg] at h₁
  have h₂ : 1-2/((t:ℝ)+1) ≤ X := H.lower
  have h₃ : 1-deficit n j w t d ≤ X*Y := by
    have ht := mul_le_mul_of_nonneg_left hy' (show 0≤2/((t:ℝ)+1) by positivity)
    change 1-(2/((t:ℝ)+1)+((d-1:ℕ):ℝ)*x) ≤ _
    change _ ≤ Y at h₁
    linarith only [mul_le_mul_of_nonneg_right h₂ hy,h₁,ht]
  have hr : ((2^w*(radius t u+1):ℕ):ℝ)*d*((2:ℝ)^n-2^(w+j))^(d-1) ≤ 2*z := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hz
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha] at h
    push_cast at h ⊢
    exact h
  have hq : 4 * (d * (2:ℝ)^scale n j w d) = d * (2:ℝ)^(w+j) * (2^n)^(d-1) := by
    exact_mod_cast scale_eq (d:=d) (n:=n) (w:=w) H.wide
  apply (mul_le_mul_of_nonneg_right h₃ (by positivity : 0≤d*(2:ℝ)^scale n j w d)).trans
  have he : 1-x = ((2:ℝ)^n-2^(w+j))/2^n := by unfold x;field_simp
  unfold X Y
  rw [he,div_pow,show d * (2:ℝ)^scale n j w d =
    d * (2:ℝ)^(w+j) * (2^n)^(d-1) / 4 by linarith only [hq]]
  field_simp
  linarith only [hr]


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
