module

public import QGCT.WalshComplex.Coordinates

/-!
# Complex energy bounds for a real target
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

abbrev Table (d : ℕ) := Matrix (BitString d) (BitString d) ℂ
variable {A : Table d}

def realPart (A : Table d) : Board d := Matrix.of fun i j => (A i j).re

def corr (A : Table d) := pairing (realPart A) false univ
def sizeSq (A : Table d) := ∑ j, ∑ i, ‖A i j‖^2

def distSq (A : Table d) := ∑ j, ∑ i, ‖(kernel false i j : ℂ) - A i j‖^2
def errors (d r : ℕ) (B : ℝ) : Set ℝ :=
  {e | ∃ A : Table d, A.rank ≤ r ∧ Budget A B ∧ distSq A = e}

theorem rank_dual (A : Table d) : (corr A)^2 ≤ A.rank * ((2:ℝ)^d * sizeSq A) := by
  obtain ⟨_, u, v, he, hu, hv⟩ := coordinates A
  have h (i j) : ⟪u i, v j⟫_ℝ = realPart A i j := real_pair he i j
  simpa only [hu, hv, sizeSq, corr] using certificate h false univ

theorem norm_dual (h : Budget A B) :
    corr A ≤ (2:ℝ)^d * (B * Real.sqrt (2^d)) := by
  obtain ⟨S, _, u, v, he, hu, hv⟩ := h
  have hn : 0 ≤ B := (sq_nonneg _).trans (hu 0)
  have hm (i j) : ⟪u i, v j⟫_ℝ = realPart A i j := real_pair he i j
  have hx : (∑ i, ‖u i‖^2) ≤ (2:ℝ)^d * B := by
    simpa only [sum_const, nsmul_eq_mul, Frames.count] using sum_le_sum (s:=univ) (fun i _ => hu i)
  have hy : (∑ i, ‖v i‖^2) ≤ (2:ℝ)^d * B := by
    simpa only [sum_const, nsmul_eq_mul, Frames.count] using sum_le_sum (s:=univ) (fun i _ => hv i)
  apply le_of_sq_le_sq _ (by positivity)
  apply (certificate hm false univ).trans
  apply (mul_le_mul hx (mul_le_mul_of_nonneg_left hy (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem pointwise (i j : BitString d) (z : ℂ) :
    ‖(kernel false i j : ℂ) - z‖^2 = 1 - 2 * (kernel false i j * z.re) + ‖z‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ), RCLike.inner_apply, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq, Walsh.unit]
  change 1 - 2 * (z * ↑(kernel false i j)).re + ‖z‖^2 = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dist_formula (A : Table d) :
    distSq A = ((2:ℝ)^d)^2 - 2*corr A + sizeSq A := by
  unfold distSq sizeSq corr pairing
  simp only [pointwise, realPart, Matrix.of_apply, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, Frames.count, mul_one, ← mul_sum]
  rw [sum_comm (f:=fun j i => kernel false i j * (A i j).re), sq]
end QGCT.WalshComplex
