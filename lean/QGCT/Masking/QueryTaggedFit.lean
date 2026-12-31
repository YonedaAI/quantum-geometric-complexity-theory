module

public import QGCT.Masking.QueryTaggedFlip

/-!
# A common list of addresses for an entire labeled family

Only samples from opposite labels contribute to false acceptance.
The proof controls the sum of the deficits over all training points,
so the same measurement also works for any sufficiently large subset.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n k q L : ℕ} {J I : Type} [Fintype J] [Fintype I]
    {δ : ℝ} {A : Module.End ℂ (Carrier n J)}

def loss (z : J → Tuples n k) (v : I → BooleanFunction n) (w : I → Bool) (i j : I) :=
  ‖inner ℂ (finger z (w i) (v i)) (finger z (!(w j)) (v j))‖^2

theorem short (v : I → BooleanFunction n) (w : I → Bool) (k : ℕ) (hL : 0 < L)
    (h : ∀ i j, w i ≠ w j → Dense.bias (v i) (v j) ^ (2*k) ≤ 1/(L:ℝ)) :
    ∃ z : Fin L → Tuples n k, ∑ j, ∑ i, loss z v w i j ≤
      Fintype.card I * (Fintype.card I * (2/(L:ℝ))) := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have he (i j) : (∑ z : Fin L → Tuples n k, loss z v w i j) ≤
      (Fintype.card (Fin L → Tuples n k):ℝ) * (2/L) := by
    by_cases hh : w i = !(w j)
    · have ht : w i ≠ w j := by simp [hh]
      simp only [loss,inner_all,hh,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      apply (mean_square _ _ k hL).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (add_le_add_right (h i j ht) _).trans_eq (by ring)
    simp only [loss,inner_all,hh,ite_false,Complex.ofReal_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  suffices (∑ z : Fin L → Tuples n k, ∑ j, ∑ i, loss z v w i j) ≤
      ∑ _ : Fin L → Tuples n k, Fintype.card I * (Fintype.card I * (2/(L:ℝ))) by
    obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty this
    exact ⟨z,hz⟩
  rw [sum_comm]
  apply (sum_le_sum fun j _ => show (∑ z : Fin L → Tuples n k, ∑ i, loss z v w i j)
      ≤ ∑ _ : I, (Fintype.card (Fin L → Tuples n k):ℝ) * (2/(L:ℝ)) from ?_).trans
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [sum_comm]
  exact sum_le_sum fun i _ => he i j

def deficit (P : BooleanFunction n → ℝ) (b : Bool) (v : BooleanFunction n) := 1-sign b * P v

theorem deficit_nonneg [Nonempty J] (hA : IsEffect A) (z : J → Tuples n k)
    (b : Bool) (v : BooleanFunction n) : 0 ≤ deficit (response A z) b v := by
  rw [deficit,response_eq]
  have hh := hA (finger z b v)
  rw [unit_all,one_pow] at hh
  linarith [hA (finger z (!b) v)]

def fit (z : J → Tuples n k) (v : I → BooleanFunction n) (w : I → Bool) (hd : 0 < δ) :=
  Free.test (fun i => finger z (w i) (v i)) hd

theorem fit_point [Nonempty J] (z : J → Tuples n k) (v : I → BooleanFunction n) (w : I → Bool)
    (hd : 0 < δ) (j : I) :
    δ * deficit (response (fit z v w hd) z) (w j) (v j) ≤ δ^2 + ∑ i, loss z v w i j := by
  let y := fun i => finger z (w i) (v i)
  have hh := Free.test_member y hd j (unit_all ..)
  have hl := Free.test_lower y hd (finger z (!(w j)) (v j))
  rw [deficit,response_eq]
  unfold fit loss
  unfold y at hh hl
  linarith only [mul_le_mul_of_nonneg_left hh hd.le,hl]

theorem fitted (v : I → BooleanFunction n) (w : I → Bool) (k : ℕ) (hL : 0 < L)
    (h : ∀ i j, w i ≠ w j → Dense.bias (v i) (v j) ^ (2*k) ≤ 1/(L:ℝ))
    (hd : 0 < δ) (hs : 2*(Fintype.card I:ℝ) ≤ (L:ℝ)*δ^2) (hq : L ≤ 2^q) :
    ∃ P : BooleanFunction n → ℝ, (∀ v b, P (fun x => b ^^ v x) = P v) ∧
      (∀ b v, 0 ≤ deficit P b v) ∧ (∑ i, deficit P (w i) (v i)) ≤ 2*δ*Fintype.card I ∧
      ∃ E : Experiment (n+2) (k+1), Sparse E (q+3) (fun _ => 0) ∧ ∀ f,
        E.accept f = (1 + sign (f (anchor n))*P (read f))/2 := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨z,hz⟩ := short v w k hL h
  have ha : IsEffect (fit z v w hd) := Free.test_valid _ hd
  refine ⟨response (fit z v w hd) z,response_flip _ _,deficit_nonneg ha z,?_,
    centered (Free.test_symm _ hd) ha z (by simpa using hq)⟩
  apply le_of_mul_le_mul_left _ hd
  rw [mul_sum]
  apply (sum_le_sum fun j _ => fit_point z v w hd j).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have ht : Fintype.card I * (2/(L:ℝ)) ≤ δ^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hs]
  linarith only [hz,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end Coherent.Tagged

end QGCT.Masking
