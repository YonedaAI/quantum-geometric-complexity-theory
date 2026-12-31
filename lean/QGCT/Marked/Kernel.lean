module

public import QGCT.Marked.Fourier

/-!
# A positive finite Poisson kernel

Reflect the geometric correlation at the antipode, then compute its
Fourier transform by two geometric sums. No limiting argument is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {L : ℕ} {z : ℂ}

def reflected (r : ℝ) (L a : ℕ) : ℂ := (r : ℂ) ^ min a (2*L-a)

def kernel (r : ℝ) (L : ℕ) (z : ℂ) := fourier (2*L) (reflected r L) z

theorem pair (r : ℝ) (hz : z ^ (2*L) = 1) :
    kernel r L z =
      (∑ a ∈ range L, (r * z⁻¹) ^ a) + (r * z) * ∑ a ∈ range L, (r * z) ^ a := by
  unfold kernel fourier
  have hsplit : 2*L = L + L := by omega
  rw [hsplit,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [reflected,min_eq_left (by omega),mul_pow]
  · rw [← sum_range_reflect (fun a => reflected r L (L+a) * z⁻¹ ^ (L+a)) L,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [reflected,min_eq_right (by omega),show 2*L-(L+(L-1-i)) = i+1 from by omega,
      ← backwards hz (by omega : L+(L-1-i) ≤ 2*L),
      show 2*L-(L+(L-1-i)) = i+1 from by omega,← pow_succ',mul_pow]

theorem antipode (hz : z ^ (2*L) = 1) : z⁻¹ ^ L = z ^ L := by
  rw [← backwards hz (by omega : L ≤ 2*L),show 2*L-L = L from by omega]

private theorem expand (a b : ℂ) (L : ℕ) (he : a ^ L = b ^ L) :
    ((∑ i ∈ range L, a ^ i) + b * ∑ i ∈ range L, b ^ i) * ((1-a)*(1-b)) =
      (1-a*b)*(1-b^L) := by
  calc
    _ = ((∑ i ∈ range L, a ^ i)*(1-a))*(1-b) +
        b*((∑ i ∈ range L, b ^ i)*(1-b))*(1-a) := by ring
    _ = _ := by rw [geom_sum_mul_neg,geom_sum_mul_neg,he]; ring

theorem identity (r : ℝ) (hL : 0 < L) (hz : z ^ (2*L) = 1) :
    kernel r L z * (Complex.normSq (1-r*z) : ℂ) =
      (1-(r : ℂ)^2) * (1-(r : ℂ)^L*z^L) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have he : ((r : ℂ) * z⁻¹)^L = ((r : ℂ)*z)^L := by rw [mul_pow,mul_pow,antipode hz]
  rw [pair r hz,Complex.normSq_eq_conj_mul_self,map_sub,map_one,map_mul,Complex.conj_ofReal,
    ← Complex.inv_eq_conj hn, expand _ _ _ he,mul_pow,
    mul_mul_mul_comm (r : ℂ) z⁻¹ (r : ℂ) z,inv_mul_cancel₀ h0,mul_one,pow_two]

end QGCT.Marked
