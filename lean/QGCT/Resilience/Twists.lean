module

public import QGCT.Resilience.Characters
public import QGCT.Resilience.Cuts

/-!
# Testing signed products of the original observables on code states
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

variable {V : E → Matrix A I ℂ} {F : J → I → Bool} {U : Finset J}

def target (V : E → Matrix A I ℂ) (F : J → I → Bool) (S : Finset J) :
    Matrix A (E × I) ℂ := Matrix.of fun a u => sign F S u.2 * V u.1 a u.2

omit [Fintype A] [Fintype W] in
theorem target_mul (P : Matrix (E × I) W ℂ) (S : Finset J) :
    target V F S * P = edit F S (fun i => ket V i * rows P i) := by
  ext a w
  simp only [edit,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fintype.sum_prod_type,rows,ket,target,of_apply,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

theorem compressed [DecidableEq I] (h : Encodes V) (hu : DistinctOn F U)
    (P : Matrix (E × I) W ℂ) :
    ∑ S ∈ U.powerset, energy (target V F S * P) ≤ (2:ℝ)^U.card * energy P := by
  simp only [target_mul]
  rw [parseval hu]
  exact mul_le_mul_of_nonneg_left (cost_le h P) (by positivity)

omit [Fintype I] [Fintype E] in
theorem target_entry (i : I) (e : E) (S : Finset J) :
    ((target V F S)ᴴ * target V F S) (e,i) (e,i) = profile V i e e := by
  simp only [Matrix.mul_apply,conjTranspose_apply,target,Matrix.of_apply,profile]
  apply sum_congr rfl
  intro a _
  rw [star_mul,sign_conj]
  calc
    _ = (sign F S i)^2 * (star (V e a i) * V e a i) := by ring
    _ = _ := by rw [sign_sq,one_mul]

theorem test_mass [DecidableEq I] (h : Encodes V) (F : J → I → Bool) (S : Finset J) :
    energy (target V F S) = Fintype.card I := by
  rw [gram,Matrix.trace,Fintype.sum_prod_type,sum_comm]
  simp only [diag_apply,target_entry]
  have he (i : I) : ∑ e, profile V i e e = 1 := h.profile_trace i
  simp [he]
end QGCT.Resilience
