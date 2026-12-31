module

public import QGCT.Masking.SampleMatch
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Binary interpolation by odd powers

One nonzero coordinate after multiplication gives every binary linear
functional on the field. Composing such a functional with Frobenius
therefore folds an even power into a term of half the exponent.
A polynomial with zero constant term and degree at most twice the
word count reduces to an odd polynomial at the measured coordinate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {m k ℓ : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : BinaryBasis m K) (r : Fin m)

/-- The map from a multiplier to the corresponding binary functional. -/
def multiplier : K →ₗ[ZMod 2] Module.Dual (ZMod 2) K :=
  ((b.coord r).compRight (ZMod 2)).comp (LinearMap.mul (ZMod 2) K)

theorem multiplier_injective : Function.Injective (multiplier b r) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hn
  have hh := LinearMap.congr_fun ha (b r / a)
  change b.coord r (a * (b r / a)) = 0 at hh
  simp [mul_div_cancel₀ _ hn, Module.Basis.coord_apply, Module.Basis.repr_self] at hh

theorem multiplier_surjective : Function.Surjective (multiplier b r) := by
  let _ := b.finiteDimensional_of_finite
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank b.toDualEquiv.finrank_eq).mp
    (multiplier_injective b r)

theorem fold_square (a : K) : ∃ c : K, ∀ y : K, b.coord r (c*y) = b.coord r (a*y^2) := by
  obtain ⟨c,hc⟩ := multiplier_surjective b r ((multiplier b r a).comp
    (FiniteField.frobeniusAlgHom (ZMod 2) K).toLinearMap)
  refine ⟨c,fun y => ?_⟩
  have hh := LinearMap.congr_fun hc y
  change b.coord r (c*y) =
    b.coord r (a * FiniteField.frobeniusAlgHom (ZMod 2) K y) at hh
  simpa [FiniteField.frobeniusAlgHom_apply] using hh

section
omit [Algebra (ZMod 2) K]

def oddEvaluate (z : Fin k → K) (y : K) : K := ∑ i, z i * y ^ (2*i.val+1)

theorem oddEvaluate_eq (z : Fin k → K) (y : K) :
    oddEvaluate z y = evaluate z (y ^ 2) * y := by
  simp [oddEvaluate,evaluate, sum_mul, pow_succ, pow_mul,mul_assoc]

theorem oddEvaluate_add (z w : Fin k → K) (y : K) :
    oddEvaluate (fun i => z i + w i) y = oddEvaluate z y + oddEvaluate w y := by
  simp [oddEvaluate,add_mul,sum_add_distrib]

@[simp] theorem oddEvaluate_zero (y : K) : oddEvaluate (fun _ : Fin k => (0 : K)) y = 0 := by
  simp [oddEvaluate]

end

theorem fold_monomial (q : ℕ) (hq : 0 < q) (hk : q ≤ 2*k) (a : K) :
    ∃ z : Fin k → K, ∀ y, b.coord r (oddEvaluate z y) = b.coord r (a*y^q) := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    rcases Nat.even_or_odd q with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · obtain ⟨c,hc⟩ := fold_square b r a
      obtain ⟨z,hz⟩ := ih t (by omega) (by omega) (by omega) c
      refine ⟨z,fun y => ?_⟩
      rw [hz,hc,sq,pow_add]
    · let i : Fin k := ⟨t,by omega⟩
      refine ⟨Pi.single i a,fun y => ?_⟩
      simp [oddEvaluate,Pi.single_apply,ite_mul,i]

/-- Joint interpolation at up to twice as many addresses as coefficient
words. Repetitions and the zero address are both allowed. -/
theorem exists_oddEvaluate_eq (ys : Fin ℓ → K) (hk : ℓ ≤ 2*k)
    (target : K → Bool) (h0 : target 0 = false) :
    ∃ z : Fin k → K, ∀ i, coord b r (oddEvaluate z (ys i)) = target (ys i) := by
  obtain ⟨u,hu⟩ := exists_evaluate_eq ys hk (fun y => setCoord b r (target y) / y)
  choose δ hδ using fun j : Fin (2*k) =>
    fold_monomial b r (j.val + 1) (Nat.succ_pos _) j.isLt (u j)
  let z (i : Fin k) := ∑ j, δ j i
  have hz (y : K) : b.coord r (oddEvaluate z y) = b.coord r (evaluate u y * y) := by
    have he : oddEvaluate z y = ∑ j, oddEvaluate (δ j) y := by
      simp only [oddEvaluate,z,sum_mul]
      exact sum_comm
    rw [he,map_sum]
    simp only [hδ,evaluate,sum_mul,map_sum,pow_succ,mul_assoc]
  refine ⟨z,fun i => ?_⟩
  have hy : evaluate u (ys i) * ys i = setCoord b r (target (ys i)) := by
    rw [hu]
    by_cases h : ys i = 0
    · simp [h,h0,setCoord]
    exact div_mul_cancel₀ _ h
  change bit.symm (b.coord r (oddEvaluate z (ys i))) = _
  rw [hz,hy]
  exact coord_setCoord b r _

end QGCT.Masking
