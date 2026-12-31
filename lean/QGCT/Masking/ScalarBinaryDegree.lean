module

public import QGCT.Masking.SubsetDistance

/-!
# Boolean degree of unsigned response differences

On the cube of subsets a response is the sum over all ordered tuples
of its tensor entries, multiplied by the indicator that the tuple
lies inside the queried subset. Each indicator has degree at most
the order, regardless of how many positions there are in the pool.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

namespace Positions.Scalar

variable {n t : ℕ} {f g : BooleanFunction n}

theorem distinct_correlation (V : Pool n) (a : BitString n) (f : BooleanFunction n) :
    correlation (fun _ => false) (distinct V).2 f a =
      ∑ x, if x ∈ V then sign (f (shift a x)) else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_coe_sort]
  exact Fintype.sum_equiv V.equivFin.symm _ _ fun i => one_mul _

theorem tuple_expansion (V : Pool n) (t : ℕ) (f : BooleanFunction n) :
    value (distinct V) t f =
      ∑ xs : Fin (2*t) → BitString n, if univ.image xs ⊆ V then moment f xs else 0 := by
  have h (a : BitString n) :
      (correlation (fun _ => false) (distinct V).2 f a)^(2*t) =
      ∑ xs : Fin (2*t) → BitString n,
        if univ.image xs ⊆ V then ∏ i, sign (f (shift a (xs i))) else 0 := by
    have hh := Fintype.prod_sum (fun (_ : Fin (2*t)) x =>
      if x ∈ V then sign (f (shift a x)) else 0)
    simp only [prod_const,card_univ,Fintype.card_fin] at hh
    rw [distinct_correlation,hh]
    apply sum_congr rfl
    intro xs _
    simp [prod_ite_zero,Finset.image_subset_iff]
  simp only [value,response,h,moment]
  rw [sum_comm]
  apply sum_congr rfl
  intro xs _
  split <;> simp_all

def residual (t : ℕ) (f g : BooleanFunction n) (V : Pool n) : ℝ :=
  value (distinct V) t f - value (distinct V) t g

theorem residual_degree (t : ℕ) (f g : BooleanFunction n) :
    Binary.Degree (2*t) (residual t f g) := by
  let u (xs : Fin (2*t) → BitString n) (V : Pool n) :=
    if univ.image xs ⊆ V then moment f xs - moment g xs else 0
  have hh : residual t f g = fun V => ∑ xs, u xs V := by
    funext V
    rw [residual,tuple_expansion,tuple_expansion,← sum_sub_distrib]
    apply sum_congr rfl
    intro xs _
    unfold u
    split <;> simp
  rw [hh]
  exact Binary.Degree.total _ u fun xs =>
    Binary.Degree.term (univ.image xs) _ (card_image_le.trans (by simp))

theorem distinguishes_many {U : Pool n}
    (h : ¬ ∀ xs : Fin (2*t) → BitString n, (∀ i, xs i ∈ U) → moment f xs = moment g xs) :
    2^U.card ≤ 2^(2*t) * #{V ∈ U.powerset | value (distinct V) t f ≠ value (distinct V) t g} := by
  rw [← subset_iff] at h
  push Not at h
  obtain ⟨V,hv,he⟩ := h
  have hh := (residual_degree t f g).distance (U := U) ⟨V,hv,sub_ne_zero.mpr he⟩
  simpa [Binary.mass,residual,sub_eq_zero] using hh

end Positions.Scalar

end QGCT.Masking
