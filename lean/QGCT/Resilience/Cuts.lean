module

public import QGCT.Resilience.RowSpace

/-!
# Energy partitions by the logical column of a boundary flattening
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

def ket (V : E → Matrix A I ℂ) (i : I) : Matrix A E ℂ :=
  Matrix.of fun a e => V e a i

def rows (P : Matrix (E × I) W ℂ) (i : I) : Matrix E W ℂ :=
  Matrix.of fun e w => P (e,i) w

theorem partition (P : Matrix (E × I) W ℂ) : ∑ i, energy (rows P i) = energy P := by
  simp only [energy,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.re_sum,rows,of_apply,Fintype.sum_prod_type]
  rw [sum_comm]

variable {V : E → Matrix A I ℂ}

omit [Fintype I] [Fintype E] in
theorem ket_gram (V : E → Matrix A I ℂ) (i : I) :
    (ket V i)ᴴ * ket V i = profile V i := rfl

omit [Fintype I] in
theorem normalized [DecidableEq I] (h : Encodes V) (i : I) : energy (ket V i) = 1 := by
  rw [gram,ket_gram,h.profile_trace,Complex.one_re]

theorem cost_le [DecidableEq I] (h : Encodes V) (P : Matrix (E × I) W ℂ) :
    ∑ i, energy (ket V i * rows P i) ≤ energy P := by
  rw [←partition P]
  apply sum_le_sum
  intro i _
  exact (product (ket V i) (rows P i)).trans (by rw [normalized h,one_mul])
end QGCT.Resilience
