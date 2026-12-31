module

public import QGCT.Contrast.Proportional

/-!
# The half-step law is the unique extremizer at every interior budget
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization
variable {n : ℕ} [NeZero n] {w : Board n} {t : ℝ}

def twist (w : Board n) : Board n := Matrix.of fun i j => w i j * sign i j

omit [NeZero n] in
theorem sign_ne (i j : Fin n) : sign i j ≠ 0 := abs_ne_zero.mp (by rw [abs_sign];norm_num)

theorem joint_pos (i j : Fin n) : 0 < joint n i j :=
  div_pos (abs_pos.mpr (div_ne_zero (inv_ne_zero (size_pos n).ne') (sin_ne i j)))
    (mul_pos (size_pos n) (width_pos n))

theorem exposed (hw : Law w) (he : Extremal w t) (h0 : 0 < t) (h1 : t < 1) :
    Supports (twist w) left right (width n) := by
  intro u v hu hv
  have hs (i j : Fin n) : sign i j * sign i j = 1 := by
    unfold sign
    split <;> simp
  have h : value (twist w) left right = 1 := by
    simp only [value,twist,Matrix.of_apply,factor,mul_assoc,hs,mul_one,hw.total]
  rw [h]
  let A : Board n := Matrix.of fun i j => ⟪u i,v j⟫
  have ha : Budget A (width n) :=
    ⟨Fin n × Bool,inferInstance,u,v,fun _ _ => rfl,hu,hv⟩
  simpa only [score,mean,A,value,twist,Matrix.of_apply,mul_assoc] using tangent hw he h0 h1 ha

theorem unique (hw : Law w) (h0 : 0 < t) (h1 : t < 1) :
    Extremal w t ↔ w = joint n := by
  refine ⟨fun he => ?_,fun h => h.symm ▸ joint_extremal n t⟩
  obtain ⟨p,hp⟩ := rigid (exposed hw he h0 h1)
    (exposed (law n) (joint_extremal n t) h0 h1) (width_pos n)
      exact_left exact_right (free_left n) (free_right n)
      (fun i j => mul_ne_zero (joint_pos i j).ne' (sign_ne i j))
  have heq (i j : Fin n) : w i j = p * joint n i j := by
    apply mul_right_cancel₀ (sign_ne i j)
    rw [mul_assoc p]
    exact hp i j
  have ht := hw.total
  simp only [heq,←mul_sum,(law n).total,mul_one] at ht
  ext i j
  rw [heq,ht,one_mul]
end QGCT.Contrast
