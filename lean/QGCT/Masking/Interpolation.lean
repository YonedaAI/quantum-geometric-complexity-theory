module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Interpolation of a bounded number of translated samples

A polynomial of degree below `k` fits any prescribed function on at
most `k` distinct field points. Repetitions in the sample are allowed
and the targets may be arbitrary functions on the whole field.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.Masking

open Polynomial

variable {K : Type*} [Field K] {k ℓ : ℕ}

/-- A polynomial given by its first `k` coefficients. -/
def evaluate (z : Fin k → K) (x : K) : K := ∑ i, z i * x ^ i.val

theorem evaluate_add (z u : Fin k → K) (x : K) :
    evaluate (fun i => z i + u i) x = evaluate z x + evaluate u x := by
  simp [evaluate, add_mul, sum_add_distrib]

@[simp] theorem evaluate_zero (x : K) : evaluate (fun _ : Fin k => (0 : K)) x = 0 := by
  simp [evaluate]

theorem evaluate_succ (z : Fin (k+1) → K) (x : K) :
    evaluate z x = evaluate (Fin.tail z) x * x + z 0 := by
  rw [evaluate, evaluate, Fin.sum_univ_succ, sum_mul, add_comm]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
  rfl

theorem exists_evaluate_eq (ys : Fin ℓ → K) (hk : ℓ ≤ k) (target : K → K) :
    ∃ z : Fin k → K, ∀ i, evaluate z (ys i) = target (ys i) := by
  classical
  let S := univ.image ys
  have hs : S.card ≤ k := (card_image_le.trans (by simpa using hk : #(univ : Finset (Fin ℓ)) ≤ k))
  let P := Lagrange.interpolate S id target
  have hdeg : P.degree < (k : WithBot ℕ) :=
    (Lagrange.degree_interpolate_lt target (Set.injOn_id (↑S : Set K))).trans_le
      (by exact_mod_cast hs)
  have he (i : Fin ℓ) : P.eval (ys i) = target (ys i) :=
    Lagrange.eval_interpolate_at_node target (Set.injOn_id (↑S : Set K)) (mem_image_of_mem _ (mem_univ i))
  refine ⟨fun j => P.coeff j.val, fun i => ?_⟩
  rw [← he i, evaluate]
  by_cases hp : P = 0
  · simp [hp]
  rw [Polynomial.eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp).mpr hdeg)]
  exact Fin.sum_univ_eq_sum_range (fun n => P.coeff n * ys i ^ n) k

end QGCT.Masking
