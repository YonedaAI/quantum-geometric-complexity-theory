module

public import QGCT.Blocks.Coordinates

/-!
# Independence within each spin block
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

theorem four {t : ℝ} (ht : |t| < 1) {a b c d : ℂ}
    (h : a • (1 : Spin) + b • tick ^ 3 + c • reflect t +
        d • (tick ^ 3 * reflect t) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs : (Real.sqrt (1-t^2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith [sq_abs t,abs_nonneg t])).ne'
  rw [third,reflect,one_fin_two,mul_fin_two] at h
  have hu := congrArg (fun A : Spin => A 0 1) h
  have hl := congrArg (fun A : Spin => A 1 0) h
  simp at hu hl
  have hc : c = 0 := by
    apply (mul_eq_zero.mp (show c * (Real.sqrt (1-t^2) : ℂ) = 0 by
      linear_combination hu / 2 + hl / 2)).resolve_right hs
  have hd : d = 0 := by
    apply (mul_eq_zero.mp (show d * (Real.sqrt (1-t^2) : ℂ) = 0 by
      linear_combination hu / 2 - hl / 2)).resolve_right hs
  have hx := congrArg (fun A : Spin => A 0 0) h
  have hy := congrArg (fun A : Spin => A 1 1) h
  simp [hc,hd] at hx hy
  exact ⟨by linear_combination hx / 2 + hy / 2,by linear_combination hx / 2 - hy / 2,hc,hd⟩

variable {x : ℕ → ℝ}

theorem local_independent (j : ℕ) (h : |x j| < 1) :
    LinearIndependent ℂ (fun r => axes x r j) := by
  rw [Fintype.linearIndependent_iff]
  intro g he r
  rw [Fin.sum_univ_four] at he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := four h (a := g 0) (b := g 1) (c := g 2) (d := g 3) he
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem scale (x : ℕ → ℝ) (k j : ℕ) :
    (Z x ^ k) j = (x j : ℂ) ^ k • (1 : Spin) := by
  rw [Pi.pow_apply,Z,smul_pow,one_pow]

theorem evaluate (x : ℕ → ℝ) (k : ℕ) (r : Fin 4) (j : ℕ) :
    coordinate x k r j = (x j : ℂ) ^ k • axes x r j := by
  rw [coordinate,Pi.mul_apply,scale,Matrix.mul_smul,mul_one]

end QGCT.Blocks
