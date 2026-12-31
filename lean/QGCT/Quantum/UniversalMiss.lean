module

public import QGCT.Quantum.UniversalSingletons

/-!
# A short random list hits every prescribed dense rectangle with high probability
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def trials (d n : ℕ) := d^2*(3*n)

private lemma half_rate {p : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (he : p*d^2+1 ≤ (d:ℝ)^2) :
    p^(d^2) ≤ (1:ℝ)/2 := by
  have h₁ : p ≤ -1/(d:ℝ)^2+1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [he]
  apply le_trans (pow_le_pow_left₀ hp (h₁.trans (Real.add_one_le_exp _)) (d^2))
  rw [← Real.exp_natCast_mul,Nat.cast_pow,
    show (d:ℝ)^2*(-1/(d:ℝ)^2) = -1 from by field_simp,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

lemma miss_rate (hd : 0 < d) (hn : 0 < Fintype.card X) (A B : Finset X)
    (ha : Fintype.card X ≤ d*A.card) (hb : Fintype.card X ≤ d*B.card) :
    (((A ×ˢ B)ᶜ).card/Fintype.card (X × X) : ℝ)^trials d (Fintype.card X) ≤
      ((1:ℝ)/2)^(3*Fintype.card X) := by
  have hh : ((A ×ˢ B)ᶜ).card*d^2 + Fintype.card (X × X) ≤ Fintype.card (X × X)*d^2 := by
    have h₁ := Nat.mul_le_mul ha hb
    have h₂ := card_add_card_compl (A ×ˢ B)
    rw [card_product,Fintype.card_prod] at h₂
    rw [Fintype.card_prod]
    linarith only [h₁,congrArg (fun x => x*d^2) h₂]
  have h₃ : 0 < Fintype.card (X × X) := by rw [Fintype.card_prod]; positivity
  rw [trials,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply half_rate (by positivity) hd
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have he : (((A ×ˢ B)ᶜ).card:ℝ)*d^2 + Fintype.card (X × X) ≤
      (Fintype.card (X × X):ℝ)*d^2 := by exact_mod_cast hh
  linarith only [he]


end QGCT.Quantum.Universal
