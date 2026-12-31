module

public import QGCT.Resilience.Energy

/-!
# A finite Parseval identity on any separating set of tests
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

open Langlands.Arithmetic

variable {F : J → I → Bool} {U : Finset J}

/-- Only the columns restricted to U need to differ. -/
def DistinctOn (F : J → I → Bool) (U : Finset J) :=
  ∀ i j, (∀ u ∈ U, F u i = F u j) → i = j

omit [Fintype I] in
theorem distinct_univ [Fintype J] (h : Separates F) : DistinctOn F univ := by
  intro i j he
  by_contra hn
  obtain ⟨u,hu⟩ := h i j hn
  exact hu (he u (mem_univ _))

omit [Fintype I] in
theorem character_sum (h : DistinctOn F U) (i j : I) :
    ∑ S ∈ U.powerset, sign F S i * sign F S j =
    if i = j then (2:ℂ)^U.card else 0 := by
  have hs : (∀ u ∈ U, F u i = F u j) ↔ i = j :=
    ⟨h i j,fun he _ _ => by rw [he]⟩
  simpa only [hs,sign] using walsh_orthogonality (fun u => F u i) (fun u => F u j) U

def edit (F : J → I → Bool) (S : Finset J) (T : I → Matrix A W ℂ) :=
  ∑ i, sign F S i • T i

omit [Fintype A] in
theorem cancellation (h : DistinctOn F U) (T : I → Matrix A W ℂ) :
    ∑ S ∈ U.powerset, edit F S T * (edit F S T)ᴴ =
    (2:ℂ)^U.card • ∑ i, T i * (T i)ᴴ := by
  simp only [edit,conjTranspose_sum,conjTranspose_smul,sign_conj,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [←Finset.sum_smul,character_sum h,ite_smul,zero_smul]
  simp

theorem parseval (h : DistinctOn F U) (T : I → Matrix A W ℂ) :
    ∑ S ∈ U.powerset, energy (edit F S T) = (2:ℝ)^U.card * ∑ i, energy (T i) := by
  simp only [energy,←Complex.re_sum,←Matrix.trace_sum]
  rw [cancellation h,trace_smul,smul_eq_mul]
  rw [show (2:ℂ)^U.card = ((2:ℝ)^U.card : ℝ) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end QGCT.Resilience
