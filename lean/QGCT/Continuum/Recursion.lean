module

public import QGCT.Continuum.Interval

/-!
# A sixth-root commutator with a logistic amplitude
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

open scoped Real

theorem phase_norm : ‖phase‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one sixth (by decide)

theorem phase_conj : conj phase = 1-phase := by
  have h := Complex.mul_conj phase
  rw [Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one] at h
  exact mul_left_cancel₀ (primitive.ne_zero (by decide)) (h.trans unit_factor.symm)

theorem phase_nonreal : phase.im ≠ 0 := by
  intro h
  have he : conj phase = phase := Complex.ext rfl (by simp [h])
  rw [phase_conj] at he
  have hp : phase = 1/2 := by linear_combination -he/2
  have hh := unit_factor
  norm_num [hp] at hh

def recur (X : Board) := D*X*star D*star X

def W : ℕ → Board
  | 0 => B*D*B*star D
  | n+1 => recur (W n)

theorem W_word (n : ℕ) : W n ∈ programs := by
  induction n with
  | zero =>
    exact programs.mul_mem (programs.mul_mem (programs.mul_mem mirror motion) mirror)
      (reverse_program motion)
  | succ n ih =>
    exact programs.mul_mem (programs.mul_mem (programs.mul_mem motion ih)
      (reverse_program motion)) (reverse_program ih)

theorem W_special (n : ℕ) (t : Site) : Special (W n t) := by
  refine ⟨congrArg (fun X : Board => X t) (valid (admissible (W_word n))).1,?_⟩
  have hd := congrArg det tick_unitary
  rw [det_mul,det_one] at hd
  have hb : (reflect t.val).det * (reflect t.val).det = 1 := by
    rw [← det_mul,← pow_two,reflect_two (t_bound t),det_one]
  cases n with
  | zero =>
    change (reflect t.val * tick * reflect t.val * tickᴴ).det = 1
    simp only [det_mul]
    calc
      _ = (reflect t.val).det * (reflect t.val).det * (tickᴴ.det * tick.det) := by ring
      _ = _ := by rw [hb,hd,one_mul]
  | succ n =>
    change (tick * W n t * tickᴴ * (W n t)ᴴ).det = 1
    have he : (W n t)ᴴ * W n t = 1 :=
      congrArg (fun X : Board => X t) (valid (admissible (W_word n))).1
    have hh := congrArg det he
    rw [det_mul,det_one] at hh
    simp only [det_mul]
    calc
      _ = ((W n t)ᴴ.det * (W n t).det) * (tickᴴ.det * tick.det) := by ring
      _ = _ := by rw [hh,hd,one_mul]

def mix (t : Site) : ℝ := t.val * √(1-t.val^2)

def a (n : ℕ) (t : Site) := W n t 0 0
def b (n : ℕ) (t : Site) := W n t 0 1

def x (n : ℕ) (t : Site) : ℝ := ‖b n t‖^2

theorem start (t : Site) : b 0 t = -phase * (mix t:ℂ) := by
  change (reflect t.val * tick * reflect t.val * tickᴴ) 0 1 = _
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [reflect,tick,mix,phase_conj]
  linear_combination -(t.val:ℂ) * (√(1-t.val^2):ℂ) * unit_factor

theorem start_sq (t : Site) : x 0 t = mix t ^ 2 := by
  rw [x,start,norm_mul,norm_neg,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end QGCT.Continuum
