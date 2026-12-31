module

public import QGCT.Masking.ProbeDifference

/-!
# Strict positivity of repeated centered differences

The second difference with step two maps an even power to a positive
linear combination of every lower even power. After d positive steps
the value is strictly positive at every integer if the original degree
is at least 2d.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Stencil

variable {t j d : ℕ}

def factor (t j : ℕ) : ℤ :=
  if Even j then 2 * 2^(2*t-j) * (2*t).choose j else 0

theorem factor_nonneg (t j : ℕ) : 0 ≤ factor t j := by
  unfold factor
  split <;> positivity

theorem factor_pos (hj : j < t) : 0 < factor t (2*j) := by
  have hp := Nat.choose_pos (show 2*j ≤ 2*t by omega)
  rw [factor,ite_eq_left (even_two_mul _)]
  positivity

def power (t : ℕ) (x : ℤ) : ℤ := x^(2*t)

theorem second_expansion (t : ℕ) :
    second 2 (power t) = fun x => ∑ j ∈ range (2*t), factor t j * power (j/2) x := by
  funext x
  simp only [second,power,sub_eq_add_neg x (2:ℤ),add_pow,sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
  rw [show ∀ A B C : ℤ, A+C+(B+C)-2*C = A+B by intros;ring,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hl := mem_range.mp hj
  by_cases he : Even j
  · have hh : Even (2*t-j) := (Nat.even_sub hl.le).mpr (by simp [he])
    rw [hh.neg_pow,factor,ite_eq_left he,Nat.two_mul_div_two_of_even he]
    ring
  have hh : Odd (2*t-j) := Nat.not_even_iff_odd.mp
    (by rw [Nat.even_sub hl.le];simp [he])
  rw [hh.neg_pow,factor,ite_eq_right he]
  ring

def result (d t : ℕ) (b : ℤ) := apply (fun _ : Fin d => 2) (power t) b

theorem result_rec (d t : ℕ) (b : ℤ) :
    result (d+1) t b = ∑ j ∈ range (2*t), factor t j * result d (j/2) b := by
  rw [result,split,second_expansion,apply_sum]
  rfl

theorem result_nonneg (d t : ℕ) (b : ℤ) : 0 ≤ result d t b := by
  induction d generalizing t with
  | zero =>
    rw [result,apply_zero,power]
    exact (even_two_mul _).pow_nonneg _
  | succ d ih =>
    rw [result_rec]
    exact sum_nonneg fun _ _ => mul_nonneg (factor_nonneg _ _) (ih _)

theorem result_pos (hd : 0 < d ∨ t = 0) (ht : d ≤ t) (b : ℤ) : 0 < result d t b := by
  induction d generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [result,apply_zero,power]
  | succ d ih =>
    rw [result_rec]
    refine sum_pos' (fun _ _ => mul_nonneg (factor_nonneg _ _) (result_nonneg _ _ _))
      ⟨2*d,mem_range.mpr (by omega),mul_pos (factor_pos ht) ?_⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ih (by omega) le_rfl

end Positions.Stencil

end QGCT.Masking
