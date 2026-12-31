module

public import QGCT.Contrast.Sines

/-!
# Exact expansion of the triangular sign by real two-dimensional modes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

theorem odd_sum (k : ℕ) (hk : k < n) :
    (∑ a : Fin n, weight a * sin (mode k (node a))) = 1 := by
  induction k with
  | zero =>
    have he (a : Fin n) : weight a * sin (mode 0 (node a)) = (n:ℝ)⁻¹ := by
      simp only [weight,mode, Nat.cast_zero,mul_zero,zero_add,one_mul]
      rw [div_mul_cancel₀ _ (sine_node a).ne']
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (size_pos n).ne']
  | succ k ih =>
    have hh := ih (by omega)
    rw [←hh,←sub_eq_zero,←sum_sub_distrib]
    have hu (a : Fin n) :
        weight a * sin (mode (k + 1) (node a)) - weight a * sin (mode k (node a)) =
        (2*(n:ℝ)⁻¹)*cos (2*((k+1:ℕ):ℝ)*node a) := by
      rw [←mul_sub,odd_step,weight]
      have hs := (sine_node a).ne'
      field_simp
    simp only [hu,←mul_sum, zero_cos _ (by omega : 0 < k+1) hk, mul_zero]

omit [NeZero n] in
theorem mode_node (i j a : Fin n) :
    mode a.val (θ i j) = (2*((i.val:ℝ)-j.val)+1)*node a := by
  unfold θ node angle mode
  ring

theorem expansion (i j : Fin n) :
    (∑ a : Fin n, weight a * sin (mode a.val (θ i j))) = sign i j := by
  rw [sign]
  split
  · next h =>
      have hh (a : Fin n) : mode a.val (θ i j) = mode (i.val-j.val) (node a) := by
        rw [mode_node,mode,Nat.cast_sub h]
      simp only [hh]
      exact odd_sum _ (by omega)
  next h =>
    have hv : i.val < j.val := lt_of_not_ge h
    have hh (a : Fin n) : mode a.val (θ i j) = -mode (j.val-i.val-1) (node a) := by
      rw [mode_node,mode,Nat.cast_sub (by omega),Nat.cast_sub hv.le]
      push_cast
      ring
    simp only [hh,sin_neg,mul_neg,sum_neg_distrib]
    rw [odd_sum _ (by omega)]

theorem pair_col (j k : Fin n) :
    (∑ i : Fin n, rot i j * sin (mode k.val (θ i j))) = 1 := by
  let f : ℝ → ℝ := fun t => (n:ℝ)⁻¹ / sin t * sin (mode k.val t)
  have hf (x : ℝ) : f (x+π) = f x := by
    have h : mode k.val (x+π) = (mode k.val x + π) + k.val*(2*π) := by
      unfold mode
      ring
    unfold f
    rw [h,sin_add_nat_mul_two_pi,sin_add_pi,sin_add_pi,div_neg,neg_mul_neg]
  exact (cycle_sum f hf j).trans (odd_sum _ k.isLt)
end QGCT.Contrast
