module

public import QGCT.Masking.SquareRoot
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Exact polynomial recovery from the pair tensor

For each input x a real polynomial of total degree at most floor(t/2)
recovers the centered sign from the unnormalized pair tensor on the
weight-t slice, for odd t. The explicit expression sums over all Walsh
frequencies. The degree bound alone gives no size bound on circuits
computing these polynomials.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial Rigidity

variable {n t : ℕ} {f : BooleanFunction n}

def displacementVariable (t : ℕ) (v : BitString n) : MvPolynomial (BitString n) ℝ :=
  (X v - C ((2:ℝ)^n - 4*t)) * C (1/4)

def spectralVariable (t : ℕ) (w : BitString n) : MvPolynomial (BitString n) ℝ :=
  ∑ v, displacementVariable t v * C (chi w v : ℝ)

def rootPolynomial (P : Polynomial ℝ) (t : ℕ) (x : BitString n) :
    MvPolynomial (BitString n) ℝ :=
  C 1 - C (2 / (2:ℝ)^n) * ∑ w, P.eval₂ C (spectralVariable t w) * C (chi w x : ℝ)

def recovery (t : ℕ) (x : BitString n) : MvPolynomial (BitString n) ℝ :=
  rootPolynomial (squareDecode t) t x

theorem displacementVariable_eval (f : BooleanFunction n) (v : BitString n) :
    eval (pairMeasurement f) (displacementVariable (Phase.count f) v) = (pairCount f v : ℝ) := by
  rw [displacementVariable,map_mul,map_sub,eval_X,eval_C,eval_C,pairMeasurement_eq]
  ring

theorem spectralVariable_eval (f : BooleanFunction n) (w : BitString n) :
    eval (pairMeasurement f) (spectralVariable (Phase.count f) w) =
      ∑ v, (pairCount f v : ℝ) * (chi w v : ℝ) := by
  simp only [spectralVariable,map_sum,map_mul,eval_C,displacementVariable_eval]

theorem root_eval (ho : Odd (Phase.count f)) {P : Polynomial ℝ}
    (hc : CorrectRoot (Phase.count f) P) (w : BitString n) :
    eval (pairMeasurement f) (P.eval₂ C (spectralVariable (Phase.count f) w)) =
      (supportCoeff (centered f) w : ℝ) := by
  rw [← hc.decode ho w,Polynomial.eval₂_eq_sum_range,Polynomial.eval_eq_sum_range]
  simp only [map_sum,map_mul,map_pow,eval_C,spectralVariable_eval]

theorem rootPolynomial_eval (ho : Odd (Phase.count f)) {P : Polynomial ℝ}
    (hc : CorrectRoot (Phase.count f) P) (x : BitString n) :
    eval (pairMeasurement f) (rootPolynomial P (Phase.count f) x) = sign (centered f x) := by
  have he : ∑ w, (supportCoeff (centered f) w : ℝ) * (chi w x : ℝ) =
      (2:ℝ)^n * (indicator (centered f) x : ℝ) := by
    exact_mod_cast support_inversion (centered f) x
  simp only [rootPolynomial,map_sub,map_mul,map_sum,eval_C,root_eval ho hc,he]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  cases h : centered f x <;> norm_num [indicator,h,sign]

theorem recovery_eval (ho : Odd (Phase.count f)) (x : BitString n) :
    eval (pairMeasurement f) (recovery (Phase.count f) x) = sign (centered f x) :=
  rootPolynomial_eval ho (squareDecode_correct _) x

theorem spectralVariable_degree (t : ℕ) (w : BitString n) :
    (spectralVariable t w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro v _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero,displacementVariable]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_sub_C_le _ _).trans (totalDegree_X v).le

theorem root_degree (P : Polynomial ℝ) (t : ℕ) (w : BitString n) :
    (P.eval₂ C (spectralVariable t w)).totalDegree ≤ P.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_pow _ _).trans
  exact (Nat.mul_le_mul_left i (spectralVariable_degree t w)).trans
    (by rw [mul_one]; exact Nat.le_of_lt_succ (mem_range.mp hi))

theorem rootPolynomial_degree (P : Polynomial ℝ) (t : ℕ) (x : BitString n) :
    (rootPolynomial P t x).totalDegree ≤ P.natDegree := by
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_C,max_eq_right (Nat.zero_le _)]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply totalDegree_finsetSum_le
  intro w _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact root_degree _ _ _

theorem recovery_degree (t : ℕ) (x : BitString n) :
    (recovery t x).totalDegree ≤ t/2 :=
  (rootPolynomial_degree _ _ _).trans (squareDecode_degree_le t)

def Recovers (n t d : ℕ) : Prop :=
  ∀ x : BitString n, ∃ P : MvPolynomial (BitString n) ℝ, P.totalDegree ≤ d ∧
    ∀ f : BooleanFunction n, Phase.count f = t →
      eval (pairMeasurement f) P = sign (centered f x)

def RecoversSign (n t d : ℕ) : Prop :=
  ∀ x : BitString n, ∃ P : MvPolynomial (BitString n) ℝ, P.totalDegree ≤ d ∧
    ∀ f : BooleanFunction n, Phase.count f = t →
      0 < eval (pairMeasurement f) P * sign (centered f x)

theorem Recovers.sign {d : ℕ} (h : Recovers n t d) : RecoversSign n t d := by
  intro x
  obtain ⟨P,hp,he⟩ := h x
  refine ⟨P,hp,fun f hf => ?_⟩
  rw [he f hf]
  cases centered f x <;> norm_num [Masking.sign]

theorem recovers {d : ℕ} (ho : Odd t) (hd : t/2 ≤ d) : Recovers n t d := by
  intro x
  refine ⟨recovery t x,(recovery_degree t x).trans hd,?_⟩
  rintro f rfl
  exact recovery_eval ho _

end QGCT.Masking
