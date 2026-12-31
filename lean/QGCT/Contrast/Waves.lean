module

public import QGCT.Contrast.Squares

/-!
# A mean-preserving family of real rank-two measurements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real Matrix
variable {n : ℕ} [NeZero n]

def harmonic (k : Fin n) : Board n :=
  Matrix.of fun i j => width n * sin (mode k.val (θ i j))

omit [NeZero n] in
theorem harmonic_rank (k : Fin n) : (harmonic k).rank ≤ 2 := by
  let u (i : Fin n) := mode k.val (node i)
  let v (j : Fin n) := mode k.val (j.val*gap n)
  let X : Board n := vecMulVec (fun i => width n*sin (u i)) (fun j => cos (v j))
  let Y : Board n := vecMulVec (fun i => -width n*cos (u i)) (fun j => sin (v j))
  have he : harmonic k = X+Y := by
    ext i j
    have hh : mode k.val (θ i j) = u i-v j := by unfold u v node θ angle mode;ring
    simp only [harmonic,Matrix.of_apply,hh,sin_sub,X,Y,Matrix.add_apply,vecMulVec]
    ring
  rw [he]
  exact (rank_plus X Y).trans (Nat.add_le_add (rank_vecMulVec_le ..) (rank_vecMulVec_le ..))

omit [NeZero n] in
theorem harmonic_square (k i j : Fin n) : (harmonic k i j)^2 ≤ (width n)^2 := by
  rw [harmonic,Matrix.of_apply,mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  have h := sin_sq_add_cos_sq (mode k.val (θ i j))
  linarith only [h,sq_nonneg (cos (mode k.val (θ i j)))]

theorem harmonic_center (i j : Fin n) :
    (∑ k : Fin n, weight k * (harmonic k i j - order n i j)) = 0 := by
  simp only [harmonic,Matrix.of_apply,order,mul_sub,sum_sub_distrib,
    mul_left_comm (weight _) (width n),←mul_sum,expansion,←sum_mul]
  exact sub_self _

omit [NeZero n] in
theorem one_step (k i j : Fin n) (x : ℝ) :
    (x + harmonic k i j - order n i j)^2 ≤
      x^2 + ((width n)^2 - 1) + 2*(x-order n i j)*(harmonic k i j-order n i j) := by
  nlinarith only [sign_square i j,harmonic_square k i j]

def correlation (w R : Board n) (k : Fin n) := mean w
  fun i j => 2*(R i j-order n i j)*(harmonic k i j-order n i j)

theorem correlation_zero (w R : Board n) :
    (∑ k, weight k * correlation w R k) = 0 := by
  unfold correlation mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [mul_left_comm (weight _) (w i j),mul_left_comm (weight _) (2*_),
    ←mul_sum,harmonic_center,mul_zero]

theorem favorable (w R : Board n) : ∃ k, correlation w R k ≤ 0 := by
  by_contra! h
  have hh := sum_pos (s:=univ) (fun k _ => mul_pos (weight_pos k) (h k)) univ_nonempty
  exact (correlation_zero w R).not_gt hh
end QGCT.Contrast
