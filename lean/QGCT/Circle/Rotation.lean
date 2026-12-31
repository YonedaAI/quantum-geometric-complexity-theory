module

public import QGCT.Circle.Nodes

/-!
# A finite rotation bound inside the unit disk

Take the product of the nodal polynomial at all m rotations of w.
The result has a lower bound that is uniform in the nodes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Polynomial

variable {n m : ℕ} {z : Fin n → ℂ} {w : ℂ}

theorem rotation (hm : 0 < m) (hw : w ≠ 0) (v : ℂ) :
    (∏ u : Marked.Modes m, (v - w*u.val)) = v ^ m - w ^ m := by
  have he := congrArg (Polynomial.eval (v/w))
    (X_pow_sub_one_eq_prod hm (Complex.isPrimitiveRoot_exp m hm.ne'))
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C] at he
  rw [← prod_coe_sort _ (fun u => v/w - u)] at he
  calc
    _ = ∏ u : Marked.Modes m, w * (v/w - u.val) := by
      refine prod_congr rfl fun u _ => ?_
      rw [mul_sub,mul_div_cancel₀ _ hw]
    _ = w^m * ((v/w)^m - 1) := by rw [prod_mul_distrib,prod_const,card_univ,Marked.size hm,← he]
    _ = _ := by rw [div_pow,mul_sub,mul_div_cancel₀ _ (pow_ne_zero m hw),mul_one]

theorem radial_lower (hm : 0 < m) (hw : w ≠ 0) (hr : ‖w‖ ≤ 1)
    (hz : ∀ i, ‖z i‖ = 1) :
    (1 - ‖w‖^m)^n ≤ ∏ u : Marked.Modes m, mass z (w * u.val) := by
  unfold mass
  rw [prod_comm,show (1 - ‖w‖^m)^n = ∏ _ : Fin n, (1 - ‖w‖^m) by simp]
  refine prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hr))
    fun i _ => ?_
  have he : (∏ u : Marked.Modes m, ‖w * u.val - z i‖) = ‖z i ^ m - w ^ m‖ := by
    rw [← rotation hm hw,norm_prod]
    exact prod_congr rfl fun _ _ => norm_sub_rev _ _
  rw [he]
  simpa only [norm_pow,hz,one_pow] using norm_sub_norm_le (z i ^ m) (w ^ m)

theorem radial (hm : 0 < m) (hw : w ≠ 0) (hr : ‖w‖ ≤ 1) (hz : ∀ i, ‖z i‖ = 1)
    {B E : ℝ} (hb : ∀ t, ‖t‖ = ‖w‖ → mass z t ≤ B)
    (he : mass z w ≤ B * E) :
    (1 - ‖w‖ ^ m)^n ≤ B ^ m * E := by
  let e : Marked.Modes m := ⟨1,(mem_nthRootsFinset hm _).mpr (one_pow _)⟩
  refine (radial_lower hm hw hr hz).trans ?_
  apply le_trans (b := ∏ u : Marked.Modes m, B * (if e = u then E else 1))
  · refine prod_le_prod₀ (fun _ _ => mass_nonneg _ _) fun u _ => ?_
    split
    · rename_i h
      subst u
      simpa [e] using he
    · rw [mul_one]
      exact hb _ (by rw [norm_mul,Marked.norm hm,mul_one])
  rw [prod_mul_distrib,prod_const,card_univ,Marked.size hm,
    prod_ite_eq_of_mem univ e (fun _ => E) (mem_univ e)]

end QGCT.Circle
