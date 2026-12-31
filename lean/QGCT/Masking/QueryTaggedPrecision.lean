module

public import QGCT.Masking.QueryTaggedDelta

/-!
# A normalized arithmetic error at every larger power

For power c the estimate has numerator proportional to √m and
denominator (√M)^(c+1). The same bound then applies at every power
at least c, with no further loss in the number of powers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (distance)

variable {n m d k c j r t : ℕ} {A E : Finset (BitString n)} {v : BooleanFunction n}
    {f g : BooleanFunction n} {z ε L : ℝ}

def error (n m d k c : ℕ) :=
  (constant n d k c:ℝ) * Real.sqrt m / (root n)^(c+1)

def Controls (f g : BooleanFunction n) (c d : ℕ) (ε : ℝ) :=
  ∀ j ≥ c, ∀ r ≤ d, Cycles.Close f g j r (ε*(2^n)^j)

theorem Controls.normal (h : Controls f g c d ε) (hj : c ≤ j) (hr : r ≤ d)
    (xs : Fin r → BitString n) :
    |moment f xs ^ j - moment g xs ^ j| / (2^n)^j ≤ ε :=
  (div_le_iff₀ (by positivity)).mpr (h _ hj _ hr xs)

theorem Controls.close (h : Controls f g c d ε) (he : ε ≤ 1/z^n) : Close f g c d z :=
  fun _ hj _ hr xs => (Cycles.normalize ..).mp ((h.normal hj hr xs).trans he)

theorem Controls.detect (h : Controls f g c d ε) (he : 0 ≤ ε) (hj : c ≤ j)
    (ht : 2*t ≤ d) {F : Experiment n t} (hF : Cycles.AcceptanceBudget F L) :
    distance F j g f ≤ L*ε := by
  rw [distance,abs_sub_comm,div_le_iff₀ (by positivity),mul_assoc]
  exact hF.control (by positivity) (fun r hr => h _ hj _ (hr.trans ht))

theorem scale (n m d k : ℕ) (hc : 0 < c) (hj : c ≤ j) :
    (2*((bound n d k:ℝ)*root n))^(c-1) * (delta d k * Real.sqrt m) * (2^n)^(j-c) =
      error n m d k c * (2^n)^j := by
  have hh : root n ^ (c-1) * root n ^ (c+1) = (2^n)^c := by
    rw [← pow_add,show c-1+(c+1) = 2*c by omega,pow_mul,root_sq]
  have he : ((2:ℝ)^n)^j = (2^n)^c * (2^n)^(j-c) := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  rw [he,← hh,error,constant]
  push_cast
  have hp := root_pos n
  field_simp
  ring

theorem controls (ha : #A = 2*d+1) (h : SparseOffsets A) (hv : Satisfies v d k E)
    (hg : Oscillation.Good (width d) v) (hc : 0 < c)
    (hl : 2*((bound n d k:ℝ)*root n) ≤ 2^n) :
    Controls (table (flipSet (broadcast A v) E) v) (table (broadcast A v) v) c d
      (error n #E d k c) := by
  have hp := root_pos n
  have he : 0 ≤ error n #E d k c := by unfold error;positivity
  intro j hj r hr xs
  rcases precise ha h hv hg hr xs with hh|⟨hf,hh⟩
  · rw [hh,sub_self,abs_zero]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : n ≤ n+2)) j) he)
  rw [← scale _ _ _ _ hc hj]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [show j+1-c = j-(c-1) by omega]
  apply (Dense.high_difference hf hh hl (by omega : c-1 ≤ j)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moment_delta ha h hv hr xs)
    (by positivity)) (by positivity)

end Coherent.Tagged

end QGCT.Masking
