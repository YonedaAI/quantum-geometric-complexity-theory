module

public import QGCT.Circle.Rotation

/-!
# Truncating at any order

The prefix carries the part of the nodal polynomial tested by a
geometric autocorrelation on a symmetric time window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Polynomial
variable {n L j : ℕ} {w : ℂ} {z : Fin n → ℂ}

def prefixValue {K : Type*} [CommRing K] (z : Fin n → K) (L : ℕ) (w : K) :=
  ∑ j ∈ range (n+1), if j < L then (nodes z).coeff j * w ^ j else 0

theorem map_prefix {K F : Type*} [CommRing K] [CommRing F] (f : K →+* F)
    (z : Fin n → K) (L : ℕ) (w : K) :
    f (prefixValue z L w) = prefixValue (f ∘ z) L (f w) := by
  simp [prefixValue,map_sum,apply_ite f,coeff_nodes]

theorem prefix_long (hz : ∀ i, ‖z i‖ = 1) (hw : ‖w‖ < 1)
    (he : prefixValue z L w = 0) : L ≤ n := by
  by_contra! h
  have hh : (nodes z).eval w = 0 := by
    rw [eval_eq_sum_range' (n := n+1) (by rw [degree_nodes]; omega)]
    apply Eq.trans _ he
    exact sum_congr rfl fun j hj => (ite_eq_left (show j < L from (mem_range.mp hj).trans_le h)).symm
  rw [nodes,eval_prod] at hh
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hh
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  exact hw.ne (hi ▸ hz i)

theorem truncate (hr : ‖w‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ B)
    (L : ℕ) :
    ‖(nodes z).eval w - prefixValue z L w‖ ≤ (n+1 : ℝ)*B*‖w‖^L := by
  rw [eval_eq_sum_range' (n := n+1) (by rw [degree_nodes]; omega),prefixValue,← sum_sub_distrib]
  apply le_trans (b := ∑ _ ∈ range (n+1), B*‖w‖^L)
  · refine norm_sum_le_of_le _ fun j hj => ?_
    split
    · rw [sub_self,norm_zero]
      positivity
    · rename_i h
      rw [sub_zero,norm_mul,norm_pow]
      exact mul_le_mul (coeff_bound hb (Nat.le_of_lt_succ (mem_range.mp hj)))
        (pow_le_pow_of_le_one (norm_nonneg _) hr (le_of_not_gt h)) (by positivity) hB
  simp [mul_assoc]

theorem inside (hr : ‖w‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ B)
    (hz : ∀ i, ‖z i‖ = 1) (hw : w ≠ 0) {m : ℕ} (hm : 0 < m)
    {E s : ℝ} (hE : 0 ≤ E) (hs : ‖w‖ ≤ s) (he : ‖prefixValue z L w‖ ≤ E * B * s^L) :
    (1 - ‖w‖^m)^n ≤ ((n+1+E : ℝ)*B) ^ m * s^L := by
  apply radial hm hw hr hz
  · intro t ht
    have hh := truncate (ht.trans_le hr) hB hb 0
    simp [prefixValue] at hh
    rw [← nodal]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  · rw [← nodal,add_mul,add_mul]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ((truncate hr hB hb L).trans ?_) he)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hs _) (by positivity)

end QGCT.Circle
