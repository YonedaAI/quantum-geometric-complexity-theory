module

public import QGCT.Circle.Growth
public import QGCT.Marked.Fourier
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Coefficient bounds by finite Fourier inversion

No analytic continuation is needed to control the coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Polynomial
variable {n j : ℕ} {z : Fin n → ℂ}

def nodes {K : Type*} [CommRing K] (w : Fin n → K) : K[X] :=
  ∏ i, (X - C (w i))

theorem degree_nodes {K : Type*} [CommRing K] [Nontrivial K] (w : Fin n → K) :
    (nodes w).natDegree = n := by
  rw [nodes,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem map_nodes {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') (w : Fin n → K) :
    (nodes w).map f = nodes (f ∘ w) := by
  simp [nodes,Polynomial.map_prod]

theorem coeff_nodes {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') (w : Fin n → K)
    (i : ℕ) : f ((nodes w).coeff i) = (nodes (f ∘ w)).coeff i := by
  rw [← map_nodes,coeff_map]

theorem vanishes (z : Fin n → ℂ) (i : Fin n) : (nodes z).eval (z i) = 0 := by
  rw [nodes,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem nodal (z : Fin n → ℂ) (u : ℂ) : ‖(nodes z).eval u‖ = mass z u := by
  simp [nodes,mass,eval_prod,norm_prod]

theorem coeff_bound {B : ℝ} (h : ∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ B)
    (hj : j ≤ n) : ‖(nodes z).coeff j‖ ≤ B := by
  let N := n+1
  have hn : 0 < N := Nat.succ_pos _
  have hN : 0 < (N : ℝ) := by positivity
  have he (u : Marked.Modes N) :
      Marked.fourier N (nodes z).coeff u.val = (nodes z).eval u.val⁻¹ := by
    rw [eval_eq_sum_range' (n := N) (by rw [degree_nodes]; exact Nat.lt_succ_self n)]
    rfl
  apply le_of_mul_le_mul_right _ hN
  rw [← Complex.norm_natCast (n := N),← norm_mul,← Marked.inversion _ (show j < N from Nat.lt_succ_of_le hj)]
  apply le_trans (b := ∑ _ : Marked.Modes N, B)
  · refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_mul,norm_pow,Marked.norm hn,one_pow,mul_one,he,nodal]
    exact h _ (by rw [norm_inv,Marked.norm hn,inv_one])
  rw [sum_const,card_univ,Marked.size hn,nsmul_eq_mul,Complex.norm_natCast,mul_comm]

end QGCT.Circle
