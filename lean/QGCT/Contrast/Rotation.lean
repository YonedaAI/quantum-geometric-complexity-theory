module

public import QGCT.Contrast.Expansion

/-!
# A real orthogonal matrix with the prescribed triangular signs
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

theorem col_energy (j : Fin n) : ∑ i, rot i j * rot i j = 1 := by
  have h (i : Fin n) : rot i j * rot i j =
      (n:ℝ)⁻¹ * ∑ k : Fin n, rot i j * sin (mode k.val (θ i j)) := by
    rw [←mul_sum,mul_left_comm,←rotate_entry]
  simp only [h]
  rw [←mul_sum,sum_comm]
  simp only [pair_col,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,inv_mul_cancel₀ (size_pos n).ne']

theorem col_cross {j k : Fin n} (h : j < k) :
    ∑ i, rot i j * rot i k = 0 := by
  have hr (i : Fin n) :
      rot i j * rot i k * sin (((k.val:ℝ)-j.val)*gap n) =
      ((n:ℝ)⁻¹)^2 * (cot (θ i k) - cot (θ i j)) := by
    have he : ((k.val:ℝ)-j.val)*gap n = θ i j - θ i k := by
      unfold θ angle
      ring
    rw [he,sin_sub,rot,rot,cot_eq_cos_div_sin,cot_eq_cos_div_sin]
    have h1 := sin_ne i j
    have h2 := sin_ne i k
    field_simp
  apply (mul_eq_zero.mp (show (∑ i, rot i j * rot i k) *
      sin (((k.val:ℝ)-j.val)*gap n) = 0 from ?_)).resolve_right (sep h).ne'
  rw [sum_mul]
  simp only [hr, ←mul_sum, sum_sub_distrib,cot_col, sub_zero,mul_zero]

theorem orthogonal (j k : Fin n) :
    ∑ i, rot i j * rot i k = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with h|h|h
  · rw [ite_eq_right h.ne,col_cross h]
  · rw [h,ite_eq_left rfl,col_energy]
  rw [ite_eq_right h.ne']
  simpa only [mul_comm] using col_cross h

def operator (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of rot

theorem isometry (n : ℕ) [NeZero n] :
    (operator n).transpose * operator n = 1 := by
  ext j k
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact orthogonal j k

theorem amplitude_sign (i j : Fin n) : 0 < operator n i j ↔ j ≤ i := by
  change 0 < rot i j ↔ _
  constructor
  · contrapose!
    intro h
    exact (div_neg_of_pos_of_neg (inv_pos.mpr (size_pos _)) (upper h)).le
  exact fun h => div_pos (inv_pos.mpr (size_pos _)) (lower h)
end QGCT.Contrast
