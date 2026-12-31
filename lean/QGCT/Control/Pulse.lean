module

public import QGCT.Control.Uses

/-!
# A pulse sequence attaining the angular threshold
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open Real

def pulse : ℕ → List Bool
  | 0 => []
  | k+1 => false :: false :: false :: true :: pulse k

variable {t x : ℝ}

theorem pulse_price (k : ℕ) : (pulse k).count true = k := by
  induction k <;> simp [pulse, *]

theorem pulse_length (k : ℕ) : (pulse k).length = 4*k := by
  induction k <;> simp [pulse,mul_add, *]

theorem pulse_turn (ht : 0 ≤ t) (hu : t ≤ 1) :
    tick ^ 3 * reflect t = tilt (π/2 - arcsin t) := by
  rw [third,tilt,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub,
    sin_arcsin (by linarith) hu,cos_arcsin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect,frame,Matrix.mul_apply,Fin.sum_univ_two]

theorem pulse_run (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    run t (pulse k) = tilt (k * (π/2 - arcsin t)) := by
  rw [← tilt_pow,← pulse_turn ht hu]
  induction k with
  | zero => simp [pulse,run]
  | succ k ih =>
    rw [pulse,cons,cons,cons,cons,ih,pow_succ' (tick ^ 3 * reflect t)]
    simp only [act,pow_succ tick,pow_zero,one_mul,Matrix.mul_assoc]

theorem mixed_tilt : Mixed (tilt x) ↔ 1/2 ≤ |cos x| ∧ 1/2 ≤ |sin x| := by
  change (1/2 ≤ ‖(↑(cos x) : ℂ)‖ ∧ 1/2 ≤ ‖-conj (↑(sin x):ℂ)‖) ↔ _
  rw [norm_neg,Complex.norm_conj,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]

theorem quarter_turn (h : Mixed (tilt x)) : Mixed (tilt (x + π/2)) := by
  rw [mixed_tilt] at h ⊢
  simpa [cos_add,sin_add] using And.symm h

theorem pulse_hits (ht : 0 ≤ t) (hu : t ≤ 1) {k : ℕ}
    (hl : π/6 ≤ k * arcsin t) (hh : k * arcsin t ≤ π/3) :
    Mixed (run t (pulse k)) := by
  have hm : Mixed (tilt (-(k * arcsin t))) := by
    rw [mixed_tilt,cos_neg,sin_neg,abs_neg]
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) hh
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hl
    rw [sin_pi_div_six] at hs
    rw [cos_pi_div_three] at hc
    exact ⟨hc.trans (le_abs_self _),hs.trans (le_abs_self _)⟩
  have hj (n : ℕ) : Mixed (tilt (-(k * arcsin t) + n * (π/2))) := by
    induction n with
    | zero => simpa using hm
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; exact quarter_turn ih
  rw [pulse_run ht hu,show (k:ℝ)*(π/2-arcsin t) = -(k * arcsin t) + k*(π/2) by ring]
  exact hj k

end QGCT.Control
