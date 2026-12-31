module

public import QGCT.Torsion.Trace

/-!
# A sixth root and two short words

One trace certifies integrality. The other bounds the conjugates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

abbrev Spin := Matrix (Fin 2) (Fin 2) ℂ

def phase : ℂ := -Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

theorem cube : phase ^ 3 = -1 := by
  rw [phase,Odd.neg_pow (by decide : Odd 3),
    (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one]

theorem sixth : phase ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl,pow_mul,cube,neg_one_sq]

theorem unit_factor : phase * (1 - phase) = 1 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_sub_one_eq (by decide)
  rw [show Nat.pred 3 = 2 from rfl,sum_range_succ,sum_range_succ,sum_range_zero,
    pow_zero,pow_one] at h
  unfold phase
  linear_combination -h

def tick : Spin := !![1,0;0,phase]

theorem third : tick ^ 3 = !![1,0;0,-1] := by
  rw [tick,show 3 = 2 + 1 from rfl,pow_succ,pow_two,mul_fin_two,mul_fin_two]
  have h := cube
  rw [pow_succ,pow_two] at h
  simp [h]

theorem tick_return : tick ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl,pow_mul,third,pow_two,mul_fin_two,one_fin_two]
  simp

theorem tick_unitary : tickᴴ * tick = 1 := by
  have h : star phase * phase = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one sixth (by decide),one_pow,Complex.ofReal_one]
  have he : tickᴴ = !![1,0;0,star phase] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tick]
  rw [he,tick,mul_fin_two,one_fin_two]
  simpa using h

def reflect (t : ℝ) : Spin := !![↑t,↑(Real.sqrt (1-t^2));↑(Real.sqrt (1-t^2)),-↑t]

theorem reflect_two {t : ℝ} (ht : |t| ≤ 1) : reflect t ^ 2 = 1 := by
  have he : (t : ℂ)^2 + (Real.sqrt (1-t^2) : ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
      Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])]
    norm_num
  rw [reflect,pow_two,mul_fin_two,one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination he | ring

theorem reflect_self (t : ℝ) : (reflect t)ᴴ = reflect t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

theorem reflect_unitary {t : ℝ} (ht : |t| ≤ 1) : (reflect t)ᴴ * reflect t = 1 := by
  rw [reflect_self,← pow_two,reflect_two ht]

theorem one_reading (t : ℝ) : phase * (tick * reflect t).trace = t := by
  rw [tick,reflect,mul_fin_two,trace_fin_two_of]
  linear_combination (t : ℂ) * unit_factor

theorem three_reading (t : ℝ) : (tick ^ 3 * reflect t).trace = 2 * (t : ℂ) := by
  rw [third,reflect,mul_fin_two,trace_fin_two_of]
  ring

theorem short_words {t : ℝ} (h : |t| < 1)
    (h₁ : Returns (tick * reflect t)) (h₃ : Returns (tick ^ 3 * reflect t)) : t = 0 := by
  have hi : IsIntegral ℤ (t : ℂ) := by
    rw [← one_reading]
    exact (IsIntegral.of_pow (by decide : 0 < 6) (by rw [sixth]; exact isIntegral_one)).mul
      (integral h₁)
  have he := obstruction h₃ (t := (t : ℂ)) (by simpa using three_reading t) hi
    (by simpa using h)
  exact Complex.ofReal_eq_zero.mp he

end QGCT.Torsion
