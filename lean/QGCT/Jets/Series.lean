module

public import QGCT.Jets.Independence
public import Mathlib.Data.Finset.MulAntidiagonal

/-!
# Exponential sums with well-ordered frequencies

The representation can have repeated frequencies and signed
coefficients. Closure under multiplication uses the fact that
sums of two well-ordered subsets of the real line are well ordered.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real
open scoped Pointwise

def Series (f : ℕ → ℝ) :=
  ∃ (ι : Type) (a c : ι → ℝ), (Set.range a).IsWF ∧
    ∀ n, HasSum (fun i => c i * exp (-a i)^n) (f n)

namespace Series

variable {f u : ℕ → ℝ}

theorem single (t c : ℝ) : Series (fun n => c * exp (-t)^n) :=
  ⟨Unit,fun _ => t,fun _ => c,(Set.finite_range _).isWF,fun _ => hasSum_unique _⟩

theorem constant (c : ℝ) : Series (fun _ => c) := by
  simpa using single 0 c

theorem add (hf : Series f) (hu : Series u) : Series (fun n => f n + u n) := by
  obtain ⟨ι,a,c,ha,hs⟩ := hf
  obtain ⟨κ,b,d,hb,ht⟩ := hu
  refine ⟨ι ⊕ κ,Sum.elim a b,Sum.elim c d,(ha.union hb).mono ?_,fun n => ?_⟩
  · rintro _ ⟨x,rfl⟩
    cases x with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  exact HasSum.sum (hs n) (ht n)

theorem absolute {ι : Type} {a : ι → ℝ} (ha : Summable a) : Summable (fun i => ‖a i‖) := by
  simpa only [Real.norm_eq_abs] using ha.abs

theorem mul (hf : Series f) (hu : Series u) : Series (fun n => f n * u n) := by
  obtain ⟨ι,a,c,ha,hs⟩ := hf
  obtain ⟨κ,b,d,hb,ht⟩ := hu
  refine ⟨ι × κ,fun x => a x.1 + b x.2,fun x => c x.1 * d x.2,
    (ha.add hb).mono ?_,fun n => ?_⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  have hh := summable_mul_of_summable_norm (absolute (hs n).summable)
    (absolute (ht n).summable)
  refine ((hs n).mul (ht n) hh).congr_fun fun x => ?_
  rw [neg_add,exp_add,mul_pow]
  ring

theorem poly {ι : Type} {v : ι → ℕ → ℝ} (hv : ∀ r, Series (v r))
    (q : MvPolynomial ι ℝ) : Series (MvPolynomial.aeval v q) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact constant c
  | add q r hq hr => rw [map_add]; exact hq.add hr
  | mul_X q r hq => rw [map_mul,MvPolynomial.aeval_X]; exact hq.mul (hv r)

end Series

theorem Law.series {p g : ℕ → ℝ} (h : Law p g) (r : ℕ) : Series (heat p g r) := by
  refine ⟨ℕ,g,coeff p g r,?_,fun n => ?_⟩
  · have hw := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone
      h.mono.monotone
    rw [Set.image_univ] at hw
    exact hw.isWF
  apply Summable.hasSum
  refine h.fin.of_norm_bounded (fun j => h.term _ _ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (exp_pos _).le (heat_range (h.lo j))

end QGCT.Jets
