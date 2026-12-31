module

public import QGCT.Marked.Kernel

/-!
# Positive weights and exact moments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {L d : ℕ} {z : ℂ} {r : ℝ}

theorem kernel_pos (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) (hz : z ^ (2*L) = 1) :
    ∃ p : ℝ, 0 < p ∧ kernel r L z = p := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have he : 1 - r*z ≠ (0 : ℂ) := by
    intro he
    have hh := congrArg (‖·‖) (sub_eq_zero.mp he)
    rw [norm_mul,Complex.norm_of_nonneg hr,hn,mul_one,norm_one] at hh
    exact hr'.ne hh.symm
  have hden := Complex.normSq_pos.mpr he
  have hs : z ^ L = 1 ∨ z ^ L = -1 := sq_eq_one_iff.mp (by
    rw [← pow_mul,mul_comm L,hz])
  obtain ⟨ε,hε,hε'⟩ : ∃ ε : ℝ, z ^ L = ε ∧ 0 < 1 - r ^ L * ε := by
    rcases hs with hs|hs
    · exact ⟨1,by simpa using hs,by rw [mul_one]; exact sub_pos.mpr (pow_lt_one₀ hr hr' hL.ne')⟩
    · exact ⟨-1,by simpa using hs,by rw [mul_neg_one,sub_neg_eq_add]; positivity⟩
  refine ⟨(1-r^2)*(1-r^L*ε)/Complex.normSq (1-r*z),div_pos (mul_pos ?_ hε') hden,?_⟩
  · exact sub_pos.mpr (pow_lt_one₀ hr hr' two_ne_zero)
  · rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hden.ne'),
      identity r hL hz,hε]
    push_cast
    rfl

def prob (r : ℝ) (L : ℕ) (z : Modes (2*L)) : ℝ :=
  (kernel r L z.val).re / ((2*L : ℕ) : ℝ)

theorem prob_pos (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) (z : Modes (2*L)) :
    0 < prob r L z := by
  obtain ⟨p,hp,he⟩ := kernel_pos hr hr' hL (power (by omega) z)
  rw [prob,he,Complex.ofReal_re]
  positivity

theorem prob_eq (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) (z : Modes (2*L)) :
    (prob r L z : ℂ) = kernel r L z.val / ((2*L : ℕ) : ℂ) := by
  obtain ⟨p,_,he⟩ := kernel_pos hr hr' hL (power (by omega) z)
  rw [prob,he,Complex.ofReal_re,Complex.ofReal_div,Complex.ofReal_natCast]

theorem atom (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) (hd : d ≤ L) :
    (∑ z : Modes (2*L), (prob r L z : ℂ) * z.val ^ d) = (r : ℂ) ^ d := by
  simp_rw [prob_eq hr hr' hL,div_mul_eq_mul_div]
  rw [← sum_div]
  unfold kernel
  rw [inversion _ (by omega : d < 2*L),mul_div_cancel_right₀ _ (by positivity),
    reflected,min_eq_left (by omega)]

end QGCT.Marked
