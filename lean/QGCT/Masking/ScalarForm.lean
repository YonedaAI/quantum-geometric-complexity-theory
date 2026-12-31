module

public import QGCT.Masking.TensorOptimal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# A polynomial encoding of the tensor on one position pool

The variables are nonnegative multiplicities of the positions. The
response polynomial is a sum of powers of linear forms. Repeated
partial differentiation extracts any selected moment, even when
some of the positions coincide.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Positions.Scalar

variable {n d m : ℕ} {f g : BooleanFunction n}

def form (z : Fin d → BitString n) (f : BooleanFunction n) (a : BitString n) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i, C (sign (f (shift a (z i)))) * X i

def polynomial (z : Fin d → BitString n) (f : BooleanFunction n)
    (u : BitString n → ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ a, C (u a) * (form z f a)^m

theorem degree_form (z : Fin d → BitString n) (f : BooleanFunction n) (a : BitString n) :
    (form z f a).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  simp

theorem degree_polynomial (z : Fin d → BitString n) (f : BooleanFunction n)
    (u : BitString n → ℝ) (m : ℕ) :
    (polynomial z f u m).totalDegree ≤ m := by
  refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left m (degree_form z f a)).trans
    (Nat.mul_one m).le)

theorem form_deriv (z : Fin d → BitString n) (f : BooleanFunction n)
    (a : BitString n) (i : Fin d) :
    pderiv i (form z f a) = C (sign (f (shift a (z i)))) := by
  simp [form,Pi.single_apply]

theorem polynomial_deriv (z : Fin d → BitString n) (f : BooleanFunction n)
    (u : BitString n → ℝ) (m : ℕ) (i : Fin d) :
    pderiv i (polynomial z f u (m+1)) =
      (↑(m+1:ℕ) : MvPolynomial (Fin d) ℝ) *
        polynomial z f (fun a => u a * sign (f (shift a (z i)))) m := by
  simp only [polynomial,map_sum,pderiv_C_mul,pderiv_pow,form_deriv,Nat.add_sub_cancel,mul_sum,
    map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem polynomial_extract {z : Fin d → BitString n} {u v : BitString n → ℝ}
    (h : polynomial z f u m = polynomial z g v m) (p : Fin m → Fin d) :
    Weighted.entry f u (z ∘ p) = Weighted.entry g v (z ∘ p) := by
  induction m generalizing u v with
  | zero =>
    simp only [polynomial,pow_zero,mul_one,← map_sum] at h
    simpa [Weighted.entry] using congrArg (eval (fun _ => (0:ℝ))) h
  | succ m ih =>
    have he := congrArg (pderiv (p 0)) h
    rw [polynomial_deriv,polynomial_deriv] at he
    have hc : (↑(m+1:ℕ) : MvPolynomial (Fin d) ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hh := ih (mul_left_cancel₀ hc he) (fun i => p i.succ)
    simpa only [Weighted.entry,Fin.prod_univ_succ,Function.comp_apply,mul_assoc] using hh

theorem extract {z : Fin d → BitString n}
    (h : polynomial z f (fun _ => 1) m = polynomial z g (fun _ => 1) m)
    (p : Fin m → Fin d) : moment f (z ∘ p) = moment g (z ∘ p) := by
  simpa [Weighted.entry,moment] using polynomial_extract h p

end Positions.Scalar

end QGCT.Masking
