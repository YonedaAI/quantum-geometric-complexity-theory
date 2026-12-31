module

public import QGCT.Resolution.Transfer

/-!
# Reaching the opposite semicircle within a measured spectral window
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

variable (z t : Circle)

def ratioAt (m : ℕ) : Circle := (z⁻¹ * t)^m

theorem ratio_eq (m : ℕ) : (ratioAt z t m : ℂ) = weight z m * (t:ℂ)^m := by
  rw [ratioAt,mul_pow,Circle.coe_mul,Circle.coe_pow,Circle.coe_pow,Circle.coe_inv,weight]

theorem small_real {K : ℕ} (hK : 0 < K) (h : 4 ≤ (K:ℝ)*‖(t:ℂ)-z‖) :
    ∃ m < K, (ratioAt z t m : ℂ).re ≤ 1/2 := by
  have hb := (Complex.re_le_norm _).trans (edge z t K hK h)
  rw [response,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Complex.re_sum,inv_mul_le_iff₀ (by positivity : (0:ℝ) < K)] at hb
  by_contra! hn
  have hh : (∑ _i ∈ range K, (1/2:ℝ)) <
      ∑ i ∈ range K, (weight z i * (t:ℂ)^i).re := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hK.ne')
    intro i hi
    rw [← ratio_eq]
    exact hn i (mem_range.mp hi)
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  exact hh.not_ge hb

theorem twice_real (x : Circle) (hl : 0 ≤ (x:ℂ).re) (hh : (x:ℂ).re ≤ 1/2) :
    (↑(x^2) : ℂ).re ≤ 0 := by
  have hp := Circle.normSq_coe x
  rw [Complex.normSq_apply] at hp
  rw [sq,Circle.coe_mul,Complex.mul_re]
  nlinarith

theorem opposite_arc {K : ℕ} (hK : 0 < K) (h : 4 ≤ (K:ℝ)*‖(t:ℂ)-z‖) :
    ∃ m ≤ 2*K, (ratioAt z t m : ℂ).re ≤ 0 := by
  obtain ⟨j,hj,he⟩ := small_real z t hK h
  rcases le_total (ratioAt z t j : ℂ).re 0 with hh|hh
  · exact ⟨j,by omega,hh⟩
  have ht := twice_real (ratioAt z t j) hh he
  rw [ratioAt,← pow_mul] at ht
  exact ⟨j*2,by omega,ht⟩

theorem trinomial (q : Circle) (hq : (q:ℂ).re ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ 1 + (c:ℂ) * (q:ℂ) + (q:ℂ)^2 = 0 := by
  refine ⟨-2*(q:ℂ).re,by linarith,?_⟩
  have hh := Circle.normSq_coe q
  rw [Complex.normSq_apply] at hh
  apply Complex.ext <;> simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im,
    Complex.ofReal_re,Complex.ofReal_im] <;> linarith

end QGCT.Resolution
