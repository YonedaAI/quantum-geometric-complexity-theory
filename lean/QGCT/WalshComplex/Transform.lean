module

public import QGCT.WalshComplex.Phase

/-!
# A complete complex basis in every Walsh dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.WalshComplex

open Cslib QGCT.Walsh Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d r : ℕ} {B θ a : ℝ} {I J S : Type} [Fintype S]

open Cslib.BitString (signVal signVal_xor)

theorem transform (x : BitString d) :
    ∑ y, (kernel false x y : ℂ) * phase y =
      ↑(Real.sqrt (2^d)) * (omega^d * conj (phase x)) := by
  induction d with
  | zero =>
    simp [phase, kernel, dotProduct, signVal]
  | succ d ih =>
    obtain ⟨⟨s,u⟩,rfl⟩ := (Frames.coordinates d).surjective x
    change (∑ y, (kernel false (Frames.extend s u) y : ℂ) * phase y) =
      ↑(Real.sqrt (2^(d+1))) * (omega^(d+1) * conj (phase (Frames.extend s u)))
    have ht (t : Bool) :
        ∑ y, (kernel false (Frames.extend s u) (Frames.extend t y) : ℂ) *
          phase (Frames.extend t y) =
        ↑(signVal (s*t)) * root t * (↑(Real.sqrt (2^d)) * (omega^d * conj (phase u))) := by
      rw [← ih, mul_sum]
      exact sum_congr rfl fun y _ => by rw [Frames.extend_kernel, extend, Complex.ofReal_mul]; ring
    rw [← (Frames.coordinates d).sum_comp, Fintype.sum_prod_type]
    change (∑ t, ∑ y, (kernel false (Frames.extend s u) (Frames.extend t y) : ℂ) *
      phase (Frames.extend t y)) = _
    simp only [ht, ← sum_mul, one_bit]
    rw [extend, map_mul, radix, Complex.ofReal_mul, pow_succ omega]
    ring

def l (i x : BitString d) := omega^d * conj (phase (x+i))
def v (i y : BitString d) := (kernel false i y : ℂ) * phase y

theorem l_norm (i x : BitString d) : ‖l i x‖ = 1 := by
  simp [l, norm_pow, omega_unit, phase_unit]

theorem v_norm (i y : BitString d) : ‖v i y‖ = 1 := by
  have hh : ‖kernel false i y‖ = 1 := by
    rw [Real.norm_eq_abs, abs_eq (by norm_num)]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, Walsh.unit, one_pow])
  rw [v, norm_mul, Complex.norm_real, hh, phase_unit, one_mul]

theorem relation (i x : BitString d) :
    ∑ y, (kernel false x y : ℂ) * v i y = ↑(Real.sqrt (2^d)) * l i x := by
  rw [l, ← transform]
  refine sum_congr rfl fun j _ => ?_
  simp only [v, kernel, add_dotProduct, Bool.false_xor, Bool.add_eq_xor, signVal_xor,
    Complex.ofReal_mul, mul_assoc]

theorem orthogonal (i k : BitString d) :
    ∑ y, v i y * conj (v k y) = if i = k then (2:ℂ)^d else 0 := by
  have h := congrArg Complex.ofReal (Walsh.orthogonal false i k)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun y _ => ?_
  rw [v, v, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, Complex.mul_conj', phase_unit,
    Complex.ofReal_one, one_pow, mul_one, symmetric_kernel i y, symmetric_kernel k y]
end QGCT.WalshComplex
