module

public import QGCT.Masking.QueryClose

/-!
# Walsh transform on the address register of the query space

A real Walsh character is regarded as a complex scalar. The normalized
transform is a self-adjoint involution, with the workspace and target
registers left untouched.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

open Rigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def reflection (A : Module.End ℂ H) (ha : Function.Involutive A)
    (hs : A.IsSymmetric) : H ≃ₗᵢ[ℂ] H where
  toFun := A
  invFun := A
  left_inv := ha
  right_inv := ha
  map_add' := map_add A
  map_smul' := map_smul A
  norm_map' x := by
    change ‖A x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),hs,ha,inner_self_eq_norm_sq]

variable {n : ℕ} {Z : Type*} [Fintype Z]

def wal (w x : BitString n) : ℂ := chi w x

@[simp] theorem wal_star (w x : BitString n) : star (wal w x) = wal w x := by simp [wal]

theorem wal_comm (w x : BitString n) : wal w x = wal x w := by rw [wal,chi_comm,wal]

theorem wal_shift (w a x : BitString n) : wal w (shift a x) = wal w a * wal w x := by
  simp [wal,chi_shift]

theorem wal_orthogonal (x y : BitString n) :
    ∑ w, wal w x * wal w y = if x = y then (2:ℂ)^n else 0 := by
  simp only [wal,fun w => chi_comm w x,fun w => chi_comm w y]
  exact_mod_cast orthogonality x y

def scale (n : ℕ) : ℂ := ((Real.sqrt ((2:ℝ)^n))⁻¹ : ℝ)

@[simp] theorem scale_star (n : ℕ) : star (scale n) = scale n := by simp [scale]

theorem scale_sq (n : ℕ) : scale n * scale n * 2^n = 1 := by
  rw [← sq,scale,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity)]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

def walshMap (n : ℕ) (Z : Type*) [Fintype Z] : Module.End ℂ (Space n Z) where
  toFun v := WithLp.toLp 2 fun i =>
    scale n * ∑ a, wal i.1.1 a * v ((a,i.1.2),i.2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp [mul_left_comm,← mul_sum]

@[simp] theorem walshMap_apply (x : Space n Z) (w : BitString n) (z : Z) (b : Bool) :
    walshMap n Z x ((w,z),b) = scale n * ∑ a, wal w a * x ((a,z),b) := rfl

theorem walsh_involution (n : ℕ) (Z : Type*) [Fintype Z] :
    Function.Involutive (walshMap n Z) := by
  intro v
  apply PiLp.ext
  rintro ⟨⟨x,z⟩,b⟩
  simp only [walshMap_apply,fun w => wal_comm x w,
    mul_sum]
  rw [sum_comm]
  have hh (y : BitString n) :
      ∑ w, scale n * (wal w x * (scale n * (wal w y * v ((y,z),b)))) =
        scale n * scale n * (if x = y then 2^n else 0) * v ((y,z),b) := by
    rw [← wal_orthogonal,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp [hh,apply_ite,scale_sq]

theorem walsh_symmetric (n : ℕ) (Z : Type*) [Fintype Z] :
    (walshMap n Z).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro z _
  simp only [RCLike.inner_apply,walshMap_apply,map_mul,map_sum,starRingEnd_apply,
    scale_star,wal_star,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [wal_comm y x]; ring

def walsh (n : ℕ) (Z : Type*) [Fintype Z] : Space n Z ≃ₗᵢ[ℂ] Space n Z :=
  reflection _ (walsh_involution n Z) (walsh_symmetric n Z)

theorem walsh_apply (x : Space n Z) (w : BitString n) (z : Z) (b : Bool) :
    walsh n Z x ((w,z),b) = scale n * ∑ a, wal w a * x ((a,z),b) := rfl

end Coherent

end QGCT.Masking
