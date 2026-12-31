module

public import QGCT.Masking.WalshRows

/-!
# Rank deficit after independent position draws

For Walsh rows of rank at most b, one draw multiplies the expected
rank deficit by at most (b-1)/b. The argument below sums over all
lists and clears denominators throughout.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Module Submodule Rigidity

namespace Positions

variable {n b L : ℕ}

def sampled (S : Pool n) (z : Fin L → BitString n) := span ℝ (Set.range (row S ∘ z))

def missing (S : Pool n) (z : Fin L → BitString n) := rowRank S - finrank ℝ (sampled S z)

theorem sampled_le (S : Pool n) (z : Fin L → BitString n) : sampled S z ≤ rowSpace S :=
  span_mono (Set.range_comp_subset_range _ _)

theorem missing_zero (S : Pool n) (z : Fin L → BitString n) :
    missing S z = 0 ↔ sampled S z = rowSpace S := by
  rw [missing,Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => eq_of_le_of_finrank_le (sampled_le _ _) h,
    fun h => by rw [h];exact le_rfl⟩

theorem missing_cons (S : Pool n) (z : Fin L → BitString n) (x : BitString n) :
    missing S (Fin.cons x z) + outside (sampled S z) x ≤ missing S z := by
  classical
  have hl : sampled S z ≤ sampled S (Fin.cons x z) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,by simp⟩
  have hm : row S x ∈ sampled S (Fin.cons x z) :=
    subset_span ⟨0,by simp⟩
  have hd := finrank_mono hl
  have he : finrank ℝ (sampled S (Fin.cons x z)) ≤ rowRank S :=
    finrank_mono (sampled_le _ _)
  unfold missing
  by_cases hx : row S x ∈ sampled S z
  · simp [outside,hx,Nat.sub_le_sub_left hd]
  have ht : finrank ℝ (sampled S z) < finrank ℝ (sampled S (Fin.cons x z)) := by
    by_contra! hc
    rw [eq_of_le_of_finrank_le hl hc] at hx
    exact hx hm
  simp only [outside,ite_eq_right hx]
  omega

theorem missing_step {S : Pool n} (hb : 0 < b) (hr : rowRank S ≤ b)
    (z : Fin L → BitString n) :
    b * ∑ x, missing S (Fin.cons x z) ≤ (b-1)*2^n * missing S z := by
  have he := sum_le_sum (s := univ) fun x _ => missing_cons S z x
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  have hu := (outside_total (sampled S z)).trans (Nat.mul_le_mul_right _ hr)
  change Fintype.card (BitString n) * missing S z ≤ _ at hu
  have hh : Fintype.card (BitString n) = 2^n := by simp [BitString]
  rw [hh] at he hu
  simp only [Nat.cast_id] at he
  have ht := Nat.mul_le_mul_left b he
  rw [Nat.mul_add] at ht
  have hh' : (b-1)*2^n * missing S z + 2^n * missing S z =
      b*(2^n*missing S z) := by
    rw [Nat.mul_assoc,← Nat.succ_mul,show (b-1).succ = b by omega]
  omega

theorem missing_sum {S : Pool n} (hb : 0 < b) (hr : rowRank S ≤ b) (L : ℕ) :
    b^L * ∑ z : Fin L → BitString n, missing S z ≤ ((b-1)*2^n)^L * rowRank S := by
  induction L with
  | zero => simp [missing]
  | succ L ih =>
    let e := Fin.consEquiv (fun _ : Fin (L+1) => BitString n)
    have hh : ∑ z : Fin (L+1) → BitString n, missing S z =
        ∑ z : Fin L → BitString n, ∑ x, missing S (Fin.cons x z) := by
      rw [← Equiv.sum_comp e (fun z => missing S z),Fintype.sum_prod_type,sum_comm]
      rfl
    rw [hh,pow_succ,Nat.mul_assoc]
    have he := sum_le_sum (s := univ) fun z _ => missing_step hb hr z (L := L)
    rw [← mul_sum,← mul_sum] at he
    apply (Nat.mul_le_mul_left _ he).trans
    rw [mul_left_comm,pow_succ',Nat.mul_assoc ((b-1)*2^n) _ (rowRank S)]
    exact Nat.mul_le_mul_left _ ih

end Positions

end QGCT.Masking
