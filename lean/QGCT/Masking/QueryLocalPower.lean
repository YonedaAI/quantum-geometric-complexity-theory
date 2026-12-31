module

public import QGCT.Masking.QueryLeadingAtoms

/-!
# Products of translation rows and powers of signed moments

A raw local trace at odd return is a positive integral power of the
signed moment. Its Gram matrix is still a feature Gram matrix. The
row tuple may involve repetitions, and its length is the cycle count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical Matrix ComplexOrder

namespace Coherent.PlaceGram

open Witness Fingerprint Leading

variable {n q c : ℕ} {F G : Finset (BooleanFunction n)}
  {ι : Type*} [Fintype ι] {R : BooleanFunction n → ι → BooleanFunction n}
  {D : Data n q} {w : BooleanFunction n → ℂ}

def Realizes (R : BooleanFunction n → ι → BooleanFunction n) (c : ℕ) (D : Data n q) :=
  ∀ f U, (D f U:ℂ) = (∑ a, character (R f a) U.val)^c

def columns (R : BooleanFunction n → ι → BooleanFunction n) (c q : ℕ)
    (G : Finset (BooleanFunction n)) : Matrix (masks n q) (G × (Fin c → ι)) ℂ :=
  Matrix.of fun S ga => ∏ i, character (R ga.1.val (ga.2 i)) S.val

theorem Realizes.expand (h : Realizes R c D) (f : BooleanFunction n) (S T : masks n q) :
    (D f (mismatch S T):ℂ) = ∑ a : Fin c → ι,
      (∏ i, character (R f (a i)) S.val) * star (∏ i, character (R f (a i)) T.val) := by
  rw [h]
  have he := Fintype.prod_sum (fun (_ : Fin c) (a : ι) => character (R f a) (mismatch S T).val)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [he]
  apply sum_congr rfl
  intro a _
  rw [← starRingEnd_apply,map_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [real_character,multiply]

theorem Realizes.factor (h : Realizes R c D) (F : Finset (BooleanFunction n)) :
    Witness.gram D F = columns R c q F * (columns R c q F)ᴴ := by
  ext S T
  rw [Witness.gram,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,← sum_coe_sort F]
  exact sum_congr rfl fun f _ => h.expand f.val S T

theorem Realizes.rank (h : Realizes R c D) (F : Finset (BooleanFunction n)) :
    (Witness.gram D F).rank = (columns R c q F).rank := by
  rw [h.factor,Matrix.rank_self_mul_conjTranspose]

theorem Realizes.upper (h : Realizes R c D) (F : Finset (BooleanFunction n)) :
    (Witness.gram D F).rank ≤ #F*(Fintype.card ι)^c := by
  rw [h.rank]
  exact (columns R c q F).rank_le_card_width.trans_eq (by simp)

theorem Realizes.dominates (h : Realizes R c D) (hw : Cubature D F G w) :
    (Witness.gram D F).rank ≤ (Witness.gram D G).rank := by
  let B : Matrix (G × (Fin c → ι)) (masks n q) ℂ :=
    Matrix.of fun ga T => w ga.1.val * star (columns R c q G T ga)
  have he : Witness.gram D F = columns R c q G * B := by
    ext S T
    rw [Witness.gram,Matrix.of_apply,hw,Matrix.mul_apply,Fintype.sum_prod_type,← sum_coe_sort G]
    apply sum_congr rfl
    intro g _
    rw [h.expand,mul_sum]
    apply sum_congr rfl
    intro a _
    unfold B columns
    simp only [Matrix.of_apply,mul_left_comm]
  rw [he,h.rank]
  exact Matrix.rank_mul_le_left ..

end Coherent.PlaceGram

end QGCT.Masking
