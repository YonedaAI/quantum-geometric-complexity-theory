module

public import QGCT.Contrast.Rotation

/-!
# Two half steps implement a signed cyclic shift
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
variable {n : ℕ}

theorem shifted (i : Fin n) (k : Fin (n+1)) :
    rot i.castSucc k = -rot k i.succ := by
  have he : θ i.castSucc k = -θ k i.succ := by
    simp only [θ,angle,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
    ring
  rw [rot,rot,he,sin_neg,div_neg]

theorem wrapped (k : Fin (n+1)) : rot (Fin.last n) k = rot k 0 := by
  have he : θ (Fin.last n) k = π - θ k 0 := by
    simp only [θ,angle,Fin.val_last,Fin.val_zero,Nat.cast_zero]
    have hp := period (n+1)
    rw [Nat.cast_succ] at hp
    linarith only [hp]
  rw [rot,rot,he,sin_pi_sub]

theorem square_row (i : Fin n) (j : Fin (n+1)) :
    (operator (n+1) * operator (n+1)) i.castSucc j =
      if i.succ = j then -1 else 0 := by
  simp only [Matrix.mul_apply,operator,Matrix.of_apply,shifted,neg_mul,sum_neg_distrib,
    orthogonal,neg_ite,neg_zero]

theorem square_last (j : Fin (n+1)) :
    (operator (n+1) * operator (n+1)) (Fin.last n) j =
      if 0 = j then 1 else 0 := by
  simp only [Matrix.mul_apply,operator,Matrix.of_apply,wrapped,orthogonal]

theorem energy_preserved [NeZero n] (y : Fin n → H) :
    (∑ i, ‖∑ j, rot i j • y j‖^2) = ∑ j, ‖y j‖^2 := by
  simp only [←real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp [←sum_mul,orthogonal,ite_mul]
end QGCT.Contrast
