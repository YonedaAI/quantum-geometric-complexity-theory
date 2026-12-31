module

public import QGCT.Resolution.Tolerance

/-!
# Quantitative separation for a rational rotation and its inverse
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem defect (k : ℕ) :
    1 ≤ (5:ℝ)^(k+1) * ‖(point k : ℂ) - 1‖^2 := by
  have hs : ‖(point k:ℂ)-1‖^2 = 2-2*cosine k := by
    rw [norm_sub_rev,sub_eq_add_neg,← Circle.coe_neg,Rotor.square,gain,Circle.coe_neg,
      Complex.neg_re,cosine]
    ring
  have he : (5:ℝ)^(k+1) * ‖(point k:ℂ)-1‖^2 = 2*5^(k+1) - numerator (k+1) := by
    rw [hs,twice,mul_sub,mul_div_cancel₀ _ (by positivity),mul_comm]
  have h₁ : 0 < 2 - 2*cosine k := by
    linarith [(abs_lt.mp (small k)).2]
  have hp : 0 < 2*(5:ℝ)^(k+1) - numerator (k+1) := by
    rw [← he,hs]
    positivity
  have hh : 0 < 2*(5:ℤ)^(k+1) - numerator (k+1) := by exact_mod_cast hp
  rw [he]
  exact_mod_cast (show 1 ≤ 2*(5:ℤ)^(k+1) - numerator (k+1) by omega)

theorem gap {j d K : ℕ} (hj : 0 < j) (hd : j ≤ 2*(d+1)) (hK : 8*5^(d+1) ≤ K) :
    8 ≤ (K:ℝ)*‖((Rotor.step^j : Circle):ℂ)-1‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  change 8 ≤ (K:ℝ) * ‖(point j:ℂ)-1‖
  have hh := (defect j).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hd) (sq_nonneg _))
  rw [mul_comm 2, pow_mul,← mul_pow] at hh
  have he : 1 ≤ (5:ℝ)^(d+1)*‖(point j:ℂ)-1‖ :=
    (sq_le_sq₀ zero_le_one (by positivity)).mp (by simpa using hh)
  have hk : 8*(5:ℝ)^(d+1) ≤ K := by exact_mod_cast hK
  have ht := mul_le_mul_of_nonneg_right hk (norm_nonneg ((point j:ℂ)-1))
  rw [mul_assoc] at ht
  linarith

theorem translate (x y : Circle) : ‖(x:ℂ)-y‖ = ‖(↑(x*y⁻¹):ℂ)-1‖ := by
  rw [Circle.coe_mul,← mul_inv_cancel₀ (Circle.coe_ne_zero y),Circle.coe_inv,← sub_mul,
    norm_mul,norm_inv,Circle.norm_coe,inv_one,mul_one]

theorem difference (i j : ℕ) (h : i < j) :
    ‖(point j:ℂ)-point i‖ = ‖((Rotor.step^(j-i) : Circle):ℂ)-1‖ := by
  rw [translate,point,point,show Rotor.step^(j+1) =
    Rotor.step^(j-i)*Rotor.step^(i+1) by rw [← pow_add,show j-i+(i+1)=j+1 by omega],
    mul_inv_cancel_right]

theorem opposite (i j : ℕ) :
    ‖(point i:ℂ)-↑(point j)⁻¹‖ = ‖((Rotor.step^(i+1+(j+1)) : Circle):ℂ)-1‖ := by
  rw [translate,inv_inv,point,point,← pow_add]

end QGCT.Resolution
