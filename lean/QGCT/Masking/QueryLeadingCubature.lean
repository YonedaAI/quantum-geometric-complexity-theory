module

public import QGCT.Masking.QueryLeadingPrices

/-!
# Exact weighted cubature on classes of truth tables

Allow arbitrary prototype tables and arbitrary complex weights.
If their aggregate translated moments equal those of the reference
class, then their feature rank must dominate the reference rank.
Each prototype contributes at most one column per input translate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic Filter
open scoped Classical ComplexOrder

namespace Coherent.Leading

open Witness Fingerprint

variable {P n s q t : ℕ} {F G : Finset (BooleanFunction n)}
    {w : BooleanFunction n → ℂ}

def Cubature (D : BooleanFunction n → Recovery.Tests n t → ℝ)
    (F G : Finset (BooleanFunction n)) (w : BooleanFunction n → ℂ) :=
  ∀ U, ∑ f ∈ F, (D f U:ℂ) = ∑ g ∈ G, w g * (D g U:ℂ)

theorem Cubature.factor (h : Cubature (Recovery.distinct n (2*q)) F G w) :
    ∃ B : Matrix (G × BitString n) (masks n q) ℂ, matrix F q = features G q * B := by
  refine ⟨Matrix.of (fun ga T => w ga.1.val * features G q T ga),?_⟩
  ext S T
  rw [matrix,Witness.gram,Matrix.of_apply,h,Matrix.mul_apply,Fintype.sum_prod_type,← sum_coe_sort G]
  apply sum_congr rfl
  intro g _
  have he : (Recovery.distinct n (2*q) g.val (mismatch S T):ℂ) =
      walshMoment (translates g.val) univ (mismatch S T).val :=
    (translates_walsh g.val _).symm
  rw [he,walshMoment,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [Matrix.of_apply,mul_left_comm]
  exact congrArg (w g.val * ·) (multiply (translates g.val a) S T).symm

theorem Cubature.rank (h : Cubature (Recovery.distinct n (2*q)) F G w) :
    (matrix F q).rank ≤ (matrix G q).rank := by
  obtain ⟨B,hB⟩ := h.factor
  rw [hB,matrix,gram_eq,Matrix.rank_self_mul_conjTranspose]
  exact Matrix.rank_mul_le_left ..

theorem Cubature.card (h : Cubature (Recovery.distinct n (2*q)) F G w) :
    (matrix F q).rank ≤ #G*2^n := by
  obtain ⟨B,hB⟩ := h.factor
  rw [hB]
  exact (QGCT.TensorPricing.rank_le_shared_index _ _).trans_eq (by simp)

theorem Cubature.powers (h : Cubature (Recovery.distinct n (2*q)) (Table.circuits n s) G w)
    (hr : RankBounds P (Nat.log 2 s*s) #(masks n q) (matrix (Table.circuits n s) q).rank) :
    (min #(masks n q) (2^(Nat.log 2 s*s)))^P ≤ (#G*2^n)^(P+1) :=
  hr.powers.1.trans (Nat.pow_le_pow_left h.card _)

theorem Cubature.self (D : BooleanFunction n → Recovery.Tests n t → ℝ)
    (F : Finset (BooleanFunction n)) : Cubature D F F (fun _ => 1) := by
  intro U
  simp

end Coherent.Leading

end QGCT.Masking
