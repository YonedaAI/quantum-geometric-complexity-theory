module

public import QGCT.Masking.QueryTaggedSignal

/-!
# Second moments of finite samples of phase correlations

Sampling with replacement adds at most the reciprocal of the sample
size to the squared normalized overlap. We need the bound on average
across competing states, so a single common sample suffices.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples raw)

variable {n k L : ℕ}

theorem sums {A : Type} [Fintype A] (g : A → ℝ) (hg : ∀ x, g x ^ 2 = 1)
    {b : ℝ} (hb : ∑ x, g x = Fintype.card A * b) (L : ℕ) :
    (∑ z : Fin L → A, ∑ i, g (z i)) = (Fintype.card A:ℝ)^L*(L*b) ∧
    (∑ z : Fin L → A, (∑ i, g (z i))^2) =
      (Fintype.card A:ℝ)^L*(L+(L:ℝ)*(L-1)*b^2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    let e := Fin.consEquiv (fun _ : Fin (L+1) => A)
    constructor
    · rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
      simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
        sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ih.1,Fintype.card_fun,
        Fintype.card_fin,← mul_sum,hb]
      push_cast
      ring
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      add_sq,hg,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ih.2,Fintype.card_fun,
      Fintype.card_fin,← mul_sum,ih.1,← sum_mul,hb]
    push_cast
    ring

theorem corr_sq (f g : BooleanFunction n) (z : Tuples n k) : corr f g z ^ 2 = 1 := by
  simp [corr,← prod_pow,mul_pow,Mixed.sign_sq]

theorem corr_sum (f g : BooleanFunction n) (k : ℕ) :
    ∑ z : Tuples n k, corr f g z = (Fintype.card (Tuples n k):ℝ) * Dense.bias f g ^ k := by
  have he : ∑ z : Tuples n k, corr f g z = raw f g ^ k := by
    simpa only [corr,prod_const,card_univ,Fintype.card_fin,raw] using
      (Fintype.prod_sum (fun (_ : Fin k) (x : BitString n) => sign (f x)*sign (g x))).symm
  have hc : (Fintype.card (Tuples n k):ℝ) = (2^n)^k := by simp [Tuples,BitString]
  rw [he,hc,Dense.bias,div_pow]
  field_simp

theorem mean_square (f g : BooleanFunction n) (k : ℕ) (hL : 0 < L) :
    (∑ z : Fin L → Tuples n k, mean z f g ^ 2) ≤
      (Fintype.card (Fin L → Tuples n k):ℝ) * (1/L + Dense.bias f g ^ (2*k)) := by
  simp only [mean,div_pow,Fintype.card_fin,← sum_div,(sums _ (corr_sq f g) (corr_sum f g k) L).2,
    Fintype.card_fun,Nat.cast_pow,mul_comm 2 k,pow_mul]
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  field_simp
  nlinarith [show 0 ≤ (L:ℝ) * (Dense.bias f g ^ k)^2 by positivity]

theorem sampled {I H : Type} [Fintype I] [Fintype H] (u : I → BooleanFunction n)
    (v : H → BooleanFunction n) (k : ℕ) (hL : 0 < L) {η : ℝ}
    (h : ∀ i j, Dense.bias (u i) (v j) ^ (2*k) ≤ η) :
    ∃ z : Fin L → Tuples n k, ∑ j, ∑ i, mean z (u i) (v j)^2 ≤
      Fintype.card H * (Fintype.card I * (1/(L:ℝ) + η)) := by
  suffices (∑ z : Fin L → Tuples n k, ∑ j, ∑ i, mean z (u i) (v j)^2) ≤
      ∑ _ : Fin L → Tuples n k, Fintype.card H * (Fintype.card I * (1/(L:ℝ) + η)) by
    obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty this
    exact ⟨z,hz⟩
  rw [sum_comm]
  apply (sum_le_sum fun j _ => show (∑ z : Fin L → Tuples n k, ∑ i, mean z (u i) (v j)^2)
      ≤ ∑ _ : I, (Fintype.card (Fin L → Tuples n k):ℝ) * (1/(L:ℝ) + η) from ?_).trans
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [sum_comm]
  exact sum_le_sum fun i _ => (mean_square (u i) (v j) k hL).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (h i j) _) (by positivity))

end Coherent.Tagged

end QGCT.Masking
