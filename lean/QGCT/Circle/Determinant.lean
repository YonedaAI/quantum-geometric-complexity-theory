module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Data.Fintype.Perm

/-!
# Products of pairwise distances in the closed unit disk

We use the ordered product to simplify the addition of auxiliary points.
The elementary factorial determinant estimate suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

def delta (z : I → ℂ) : ℝ := ∏ i, ∏ j, if j = i then 1 else ‖z j - z i‖

theorem delta_nonneg (z : I → ℂ) : 0 ≤ delta z := by
  refine prod_nonneg fun i _ => prod_nonneg fun j _ => ?_
  split <;> positivity

theorem delta_det (z : Fin n → ℂ) : delta z = ‖(vandermonde z).det‖ ^ 2 := by
  have he : delta z = ∏ i, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, ‖z j - z i‖ := by
    refine prod_congr rfl fun i _ => ?_
    have hh : ({i} : Finset (Fin n))ᶜ = univ.filter (fun j => j ≠ i) := by ext; simp
    rw [hh,prod_filter]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [h]
  rw [he,← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => ‖z i - z j‖),
    det_vandermonde,norm_prod,← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_prod,← prod_pow]
  exact prod_congr rfl fun j _ => by rw [norm_sub_rev (z i),pow_two]

theorem delta_reindex (e : J ≃ I) (z : I → ℂ) : delta (z ∘ e) = delta z := by
  unfold delta
  refine Fintype.prod_equiv e _ _ fun i => Fintype.prod_equiv e _ _ fun j => ?_
  simp

theorem delta_add (z : I → ℂ) (w : J → ℂ) :
    delta (Sum.elim z w) =
      delta z * delta w * (∏ j, ∏ i, ‖w j - z i‖) ^ 2 := by
  unfold delta
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,ite_false,prod_mul_distrib]
  have he : (∏ j, ∏ i, ‖z i - w j‖) = ∏ j, ∏ i, ‖w j - z i‖ := by
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => norm_sub_rev _ _
  rw [he,prod_comm (f := fun i j => ‖w j - z i‖)]
  ring

theorem vandermonde_bound {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖(vandermonde z).det‖ ≤ (n : ℝ)^n := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Equiv.Perm (Fin n), (1 : ℝ))
  · refine sum_le_sum fun σ _ => ?_
    rw [norm_mul,norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [hs,one_mul]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [vandermonde_apply,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz _)
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast Nat.factorial_le_pow n

theorem disk {z : I → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    delta z ≤ ((Fintype.card I : ℝ) ^ Fintype.card I) ^ 2 := by
  rw [← delta_reindex (Fintype.equivFin I).symm z,delta_det]
  exact pow_le_pow_left₀ (norm_nonneg _) (vandermonde_bound (fun _ => hz _)) _

end QGCT.Circle
