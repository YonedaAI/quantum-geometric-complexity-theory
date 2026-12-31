module

public import QGCT.WalshComplex.Coordinates

/-!
# Quarter-turn phases produce complex vectors unbiased in every bit dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.WalshComplex

open Cslib QGCT.Walsh Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d r : ℕ} {B θ a : ℝ} {I J S : Type} [Fintype S]

open Complex
open Cslib.BitString (signVal signVal_xor)

def root (s : Bool) := if s then Complex.I else 1
def phase (x : BitString d) := ∏ i, root (x i)
def omega : ℂ := (1 + Complex.I) / (Real.sqrt 2:ℝ)

theorem root_unit (s : Bool) : ‖root s‖ = 1 := by
  cases s <;> simp [root]

theorem phase_unit (x : BitString d) : ‖phase x‖ = 1 := by
  simp only [phase, norm_prod, root_unit, prod_const_one]

theorem omega_unit : ‖omega‖ = 1 := by
  have hh : ‖(1:ℂ)+Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  rw [omega, norm_div, hh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_self (by positivity)]

theorem one_bit (s : Bool) :
    (∑ t, (signVal (s*t) : ℂ) * root t) =
    ↑(Real.sqrt 2) * omega * conj (root s) := by
  have ho : ↑(Real.sqrt 2) * omega = 1 + Complex.I := by
    unfold omega
    field_simp
  rw [ho]
  cases s <;> simp [signVal, root, Bool.mul_eq_and] <;>
    ring_nf
  simp [Complex.I_sq]
  ring

theorem extend (s : Bool) (x : BitString d) :
    phase (Frames.extend s x) = root s * phase x := by
  simp only [phase, Frames.extend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem radix (d : ℕ) :
    Real.sqrt ((2:ℝ)^(d+1)) = Real.sqrt 2 * Real.sqrt (2^d) := by
  rw [pow_succ, mul_comm, Real.sqrt_mul (by norm_num)]
end QGCT.WalshComplex
