module

public import QGCT.Resilience.Quadratic
public import QGCT.Resilience.Price

/-!
# Flatten products of products and retain exact cancellation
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
variable [DecidableEq J] {F : J → I → Bool} {U : Finset J}

omit [Fintype I] in
theorem combine (F : J → I → Bool) (i : I) (S T : Finset J) :
    sign F (symmDiff S T) i = sign F S i * sign F T i := by
  have hh : Disjoint (S \ T) (T \ S) := by
    exact Finset.disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1)
  have he : sign F S i = sign F (S ∩ T) i * sign F (S \ T) i :=
    (prod_inter_mul_prod_sdiff S T _).symm
  have he' : sign F T i = sign F (S ∩ T) i * sign F (T \ S) i := by
    rw [inter_comm]
    exact (prod_inter_mul_prod_sdiff T S _).symm
  have hs : sign F (symmDiff S T) i = sign F (S \ T) i * sign F (T \ S) i := by
    rw [Finset.symmDiff_def]
    exact prod_union hh
  rw [hs,he,he']
  linear_combination -sign F (S \ T) i * sign F (T \ S) i * sign_sq F (S ∩ T) i

omit [Fintype I] in
theorem fold_sign (F : J → I → Bool) {H : Finset (Finset J)} (hh : H ⊆ U.powerset) :
    ∃ S ⊆ U, ∀ i, sign (fused F) H i = sign F S i := by
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp [sign,walsh]⟩
  | @insert T K ht ih =>
    obtain ⟨hu,hk⟩ := insert_subset_iff.mp hh
    obtain ⟨S,hs,he⟩ := ih hk
    refine ⟨symmDiff T S,?_,fun i => ?_⟩
    · rw [Finset.symmDiff_def]
      exact union_subset (sdiff_subset.trans (mem_powerset.mp hu)) (sdiff_subset.trans hs)
    have : sign (fused F) (insert T K) i = phaseSign (fused F T i) * sign (fused F) K i :=
      Finset.prod_insert ht
    rw [this,fused_sign,he,combine]

def uses (g : W → Finset J) (S : Finset J) : ℂ :=
  ((univ.filter fun w => g w = S).card : ℂ)

variable [Fintype J]

omit [Fintype I] in
theorem count_uses (g : W → Finset J) (f : Finset J → ℂ) :
    ∑ S, uses g S * f S = ∑ w, f (g w) := by
  rw [←sum_fiberwise univ g (fun w => f (g w))]
  refine sum_congr rfl fun S _ => ?_
  rw [uses,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun w hw => congrArg f (mem_filter.mp hw).2.symm
end QGCT.Resilience
