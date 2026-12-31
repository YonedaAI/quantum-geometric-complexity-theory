module

public import QGCT.Masking.QueryInterpolationBudget
public import QGCT.Masking.QueryCircuitLift

/-!
# Cost of classical one-sided certificates for large circuit size

For every classical predicate certifying that the input truth table
exceeds budget, each positive certificate requires a constant
fraction of the circuit description length. The same lower bound
holds for its maximum submodular price and ordinary gate count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Cslib.QueryComplexity Cslib.Circuits Filter
open QGCT.Gap.Slices.Support
open scoped Classical

namespace Coherent.Table

open Interpolation

variable {n N s C : ℕ} (e : BitString n ≃ Fin N) {R : BooleanFunction N} {x : BitString N}

def Excludes (s : ℕ) (R : BooleanFunction N) :=
  ∀ g : BooleanFunction n, size g ≤ s → R (encode e g) = false

theorem exclusion_price (hs : 0 < s) (hR : Excludes e s R) (hx : R x = true) :
    (certificateComplexityAt R x:ℝ) ≤ maximumPrice {R} := by
  have ht : R ⊤ = false := hR (fun _ => true)
    ((Synthesis.const (s := inputs n) true).complexity_le.trans hs)
  have hc : IsCertificate R x (support R) := fun y h => Binary.semantic_support R h
  exact (Nat.cast_le.mpr (certificateComplexityAt_le hc)).trans (Binary.inversion_drop le_top hx ht)

structure HardCost {n : ℕ} (s C : ℕ) (R : BooleanFunction N) (x : BitString N) : Prop where
  signs : bits n s + 1 < C*certificateComplexityAt R x
  price : (bits n s:ℝ) + 1 < C*maximumPrice {R}
  gates : bits n s + 1 < C*size R

theorem hard_cost : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s, 90*n ≤ s →
    ∀ N, ∀ e : BitString n ≃ Fin N, ∀ R, Excludes e s R →
    ∀ x, R x = true → HardCost (n := n) s C R x := by
  obtain ⟨D,hD,hd⟩ := Interpolation.budget
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with n hn hn'
  intro s hs N e R hR x hx
  have h : bits n s + 1 < D*certificateComplexityAt R x := by
    obtain ⟨S,hS,hc⟩ := exists_isCertificate_card_eq R x
    by_contra! hu
    have hl : D * #(S.image e.symm) ≤ bits n s + 1 := by
      rwa [card_image_of_injective _ e.symm.injective,hc]
    obtain ⟨g,hg,hg'⟩ := hn s hs _ hl ((encode e).symm x)
    have hh : R (encode e g) = R x := hS _ (by
      intro i hi
      change g (e.symm i) = x i
      rw [hg _ (mem_image_of_mem _ hi)]
      simp [encode])
    rw [hR g hg',hx] at hh
    contradiction
  have hp : (bits n s:ℝ) + 1 < D*maximumPrice {R} := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (exclusion_price e (by omega) hR hx) (Nat.cast_nonneg D))
    exact_mod_cast h
  refine ⟨h,hp,?_⟩
  have hh := hp.trans_le (mul_le_mul_of_nonneg_left (maximum_complexity R) (Nat.cast_nonneg D))
  unfold Moments.size
  exact_mod_cast hh

end Coherent.Table

end QGCT.Masking
