module

public import QGCT.Masking.MomentPower

/-!
# Upper degree bound from an arbitrary single order

Contract a single tensor to obtain an initial segment of even Fourier
powers. Group monomials of the signed square-root polynomial into
products of these available powers. Walsh inversion then gives every
entry of the centered table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Recovery

variable {n t ℓ d : ℕ}

theorem root_readout (ho : Odd t) (hd : t/2 ≤ ℓ/2*d) (w : BitString n) :
    Readout (tensor n ℓ) t d (fun f => (supportCoeff (centered f) w : ℝ)) := by
  let P := squareDecode t
  let B (f : BooleanFunction n) := (supportCoeff f w : ℝ)^2
  have hl : P.natDegree ≤ t/2 := squareDecode_degree_le _
  have h : Readout (tensor n ℓ) t d (fun f => ∑ j ∈ range (P.natDegree+1),
      P.coeff j * B f ^ j) := by
    apply Readout.sum _ (fun j f => P.coeff j * B f ^ j)
    intro j hj
    have hj' := mem_range.mp hj
    exact (power_readout (ℓ := ℓ) (j := j) (d := d) ho (by omega) (by omega) w).scale _
  apply h.congr
  intro f hf
  have hs : B f = ∑ v, (pairCount f v : ℝ) * (chi w v : ℝ) := by
    unfold B
    exact_mod_cast (pair_transform f w).symm
  rw [← Polynomial.eval_eq_sum_range,hs]
  subst t
  exact (squareDecode_correct _).decode ho _

theorem tensor_exact_small (ho : Odd t) (hd : t/2 ≤ ℓ/2*d) :
    Exact (tensor n ℓ) t d := by
  intro x
  have h : Readout (tensor n ℓ) t d (fun f => ∑ w,
      (chi w x : ℝ) * (supportCoeff (centered f) w : ℝ)) :=
    Readout.sum _ (fun w f => (chi w x : ℝ) * (supportCoeff (centered f) w : ℝ))
      fun w _ => (root_readout ho hd w).scale _
  apply ((Readout.const 1).sub (h.scale (2/(2:ℝ)^n))).congr
  intro f _
  have he : ∑ w, (chi w x : ℝ) * (supportCoeff (centered f) w : ℝ) =
      (2:ℝ)^n * (indicator (centered f) x : ℝ) := by
    simp_rw [mul_comm (chi _ x : ℝ)]
    exact_mod_cast support_inversion (centered f) x
  rw [he,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  cases hx : centered f x <;> norm_num [indicator,hx,sign]

theorem moment_complement (f : BooleanFunction n) (xs : Fin ℓ → BitString n) :
    moment (complement f) xs = (-1:ℝ)^ℓ * moment f xs := by
  have he (b : Bool) : sign (!b) = (-1:ℝ) * sign b := by cases b <;> norm_num [sign]
  simp only [moment,complement,he,prod_mul_distrib,mul_sum,prod_const,card_univ,Fintype.card_fin]

theorem tensor_exact (ho : Odd t) (ht : t ≤ 2^n) (hd : min t (2^n-t) / 2 ≤ ℓ/2*d) :
    Exact (tensor n ℓ) t d := by
  by_cases he : t ≤ 2^n-t
  · rw [min_eq_left he] at hd
    exact tensor_exact_small ho hd
  rw [min_eq_right (by omega)] at hd
  cases n with
  | zero => exact tensor_exact_small ho (by simp at ht; omega)
  | succ n =>
    have hh : Odd (2^(n+1)-t) := by
      obtain ⟨k,hk⟩ := ho
      refine ⟨2^n-k-1,?_⟩
      rw [pow_succ] at ht ⊢
      omega
    exact (tensor_exact_small hh hd).of_complement (c := fun _ => (-1:ℝ)^ℓ)
      (by omega) moment_complement

end Recovery

end QGCT.Masking
