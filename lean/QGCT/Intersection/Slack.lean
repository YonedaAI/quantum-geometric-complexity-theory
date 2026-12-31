module

public import QGCT.Intersection.Quadratic
public import QGCT.Intersection.DiagonalMinor

/-!
# The defect retained by a two-sided amplitude test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

def err (P Q D : End 𝕜 H) (w : H) : H :=
  (D (testVec Q w) - P (Q (testVec Q w))) - (sharp : 𝕜) • testVec P w

def dev (D Q : End 𝕜 H) (w : H) : H := D (Q w) - ((sharp^2 : ℝ) : 𝕜) • w

def part (P Q D : End 𝕜 H) : End 𝕜 H := P*(D*Q) - (sharp:𝕜) • (P*Q)

theorem part_apply (P Q D : End 𝕜 H) (w : H) :
    part P Q D w = P (D (Q w)) - (sharp:𝕜) • P (Q w) := rfl

def slack (P Q D : End 𝕜 H) (w : H) : ℝ :=
  4*(1-sharp)*‖w‖^2 - (2-3*sharp/2)*(‖P w‖^2+‖Q w‖^2) +
    RCLike.re (inner 𝕜 (P w) (D (Q w))) - RCLike.re (inner 𝕜 (P w) (Q w))

theorem error_test (hp : P.IsSymmetricProjection) (hq : Q.IsSymmetricProjection)
    (hd : D.IsSymmetricProjection) {w : H} (hw : D w = w)
    (h : ∀ x : H, ‖D x - P (Q x)‖ ≤ sharp * ‖x‖) :
    ‖err P Q D w‖^2 + 2*sharp*slack P Q D w ≤ 0 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (h (testVec Q w)) 2
  rw [mul_pow,test_sq hq] at he
  rw [err,norm_sub_rev,norm_sub_sq (𝕜:=𝕜),inner_smul_real_left,norm_smul,
    RCLike.norm_ofReal,mul_pow,sq_abs,test_sq hp]
  simp only [RCLike.real_smul_eq_coe_mul,RCLike.mul_re,RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero,test_value hp hq hd hw,slack]
  linarith only [he]

theorem err_id (hq : Q.IsSymmetricProjection) {w : H} (hw : D w = w) :
    part P Q D w = P (dev D Q w) + (sharp:𝕜) • (dev D Q w + err P Q D w) := by
  have he : ((sharp^2:ℝ):𝕜) + 2*(sharp:𝕜) = 2 := by exact_mod_cast sharp_eq
  rw [part_apply,err,test_apply hq,dev,map_sub,map_smul, testVec, map_sub, map_add, hw,
    testVec]
  push_cast at he ⊢
  match_scalars <;> first | ring1 | linear_combination he | linear_combination -he |
    linear_combination (sharp:𝕜)*he
end QGCT.Intersection
