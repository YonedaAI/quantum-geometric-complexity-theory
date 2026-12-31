module

public import QGCT.Masking.QueryVectorSheeted

/-!
# A finite product test for concentration on a chosen set of payload rows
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

namespace Tilt

variable {u t : ℕ}

/-- Damping chosen so that deviations by a fraction 1/(t+1) already cost one bit per block. -/
def step (t : ℕ) : ℝ := 1/(2*((t:ℝ)+1))

theorem step_pos (t : ℕ) : 0 < step t := by unfold step;positivity

theorem step_le (t : ℕ) : step t ≤ 1 := by
  unfold step
  rw [div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α:=ℝ) t]

theorem block (t : ℕ) :
    3/2 ≤ (1 + step t)^((t+1)*(t+2)) * (1 - step t)^((t+1)*t) := by
  have h := step_pos t
  have hl := step_le t
  have hp : (2:ℝ) ≤ (1 + step t)^(2*(t+1)) := by
    apply le_trans _ (one_add_mul_le_pow (show (-2:ℝ) ≤ step t by linarith) _)
    push_cast
    unfold step
    field_simp
    linarith
  have hm : (3:ℝ)/4 ≤ (1 - (step t)^2)^((t+1)*t) := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (show (-2:ℝ) ≤ -(step t)^2 by nlinarith) _)
    push_cast
    unfold step
    field_simp
    nlinarith
  rw [show (t+1)*(t+2) = 2*(t+1)+(t+1)*t by ring,pow_add,mul_assoc,← mul_pow,
    show (1 + step t)*(1 - step t) = 1 - (step t)^2 by ring]
  exact (show (3:ℝ)/2 ≤ 2*(3/4) by norm_num).trans
    (mul_le_mul hp hm (by norm_num) (by positivity))

def span (t u : ℕ) := 4*(t+1)^2*u
def radius (t u : ℕ) := 2*(t+1)*t*u

theorem radius_le (t u : ℕ) : radius t u ≤ span t u := by
  unfold radius span
  apply Nat.mul_le_mul_right
  nlinarith

theorem boost (hd : d ≤ radius t u) :
    (2:ℝ)^u ≤ (1 + step t)^(span t u - d) * (1 - step t)^d := by
  have h := step_pos t
  have hl := step_le t
  have hv := block t
  have hb : (2:ℝ) ≤ ((1 + step t)^((t+1)*(t+2)) * (1 - step t)^((t+1)*t))^2 := by
    nlinarith only [hv]
  have hg := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hb u
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at hg
  have he : (t+1)*(t+2)*(2*u) + radius t u = span t u := by unfold span radius;ring
  have hr : (t+1)*t*(2*u) = radius t u := by unfold radius;ring
  apply hg.trans
  apply mul_le_mul (pow_le_pow_right₀ (by linarith only [h]) (by omega))
    (pow_le_pow_of_le_one (by linarith only [hl]) (by linarith only [h]) (by omega))
    (pow_nonneg (by linarith only [hl]) _) (by positivity)


end Tilt

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
