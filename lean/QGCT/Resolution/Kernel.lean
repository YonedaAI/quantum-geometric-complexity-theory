module

public import QGCT.Interferometer.Transfer

/-!
# A spectral window with normalized coefficients and finite resolution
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

variable (z t : Circle) (K : ℕ)

def weight (n : ℕ) : ℂ := ((z : ℂ)⁻¹)^n

def response : ℂ := (↑K : ℂ)⁻¹ * ∑ n ∈ range K, weight z n * (t:ℂ)^n

theorem unit (n : ℕ) : ‖weight z n‖ = 1 := by simp [weight]

theorem at_center (hK : 0 < K) : response z z K = 1 := by
  have h (n : ℕ) : weight z n * (z:ℂ)^n = 1 := by
    rw [weight,← mul_pow,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_pow]
  simp [response,h,hK.ne']

theorem edge (hK : 0 < K) (h : 4 ≤ (K:ℝ) * ‖(t:ℂ)-z‖) :
    ‖response z t K‖ ≤ 1/2 := by
  let q := (z : ℂ)⁻¹ * (t:ℂ)
  have hh : ‖q-1‖ = ‖(t:ℂ)-z‖ := by
    rw [show q-1 = (z:ℂ)⁻¹ * ((t:ℂ)-z) by
      rw [mul_sub,inv_mul_cancel₀ (Circle.coe_ne_zero _)]]
    simp
  have hn : 0 < ‖q-1‖ := by
    rw [hh]
    by_contra! he
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) he
    linarith
  have hq : q ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hn)
  have he : response z t K = (K:ℂ)⁻¹ * ∑ n ∈ range K, q^n := by
    simp only [response,weight,q,mul_pow]
  have hl : ‖q^K-1‖ ≤ 2 := by
    simpa [q,norm_pow,one_add_one_eq_two] using norm_sub_le (q^K) (1:ℂ)
  rw [he,geom_sum_eq hq,norm_mul,norm_inv,Complex.norm_natCast,norm_div,inv_mul_eq_div]
  rw [← hh] at h
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  field_simp
  nlinarith

end QGCT.Resolution
