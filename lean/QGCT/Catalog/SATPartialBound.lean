module

public import QGCT.Catalog.SATPartial

/-!
# A length charge for every partial partition

Short valid records have small total correlation. Long valid
records cover their own contribution, while invalid records require
no charge. The bound is additive over inputs and fair-coin paths.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {α : Type} {j a q : ℕ}

namespace Records

variable [Fintype α] (H : Records d α)

theorem short_bias (hb : Fintype.card α < 2^b) (hp : 0 < b) (hj : 0 < j)
    (ha : j+2*a ≤ d) :
    (∑ z ∈ H.short b j, H.gain z) ≤ population d / 2^a := by
  have hc : ((H.short b j).card : ℝ) ≤ population d :=
    Nat.cast_le.mpr (card_le_univ _)
  have hu : ((H.short b j).image H.label).card ≤ 2^j := by
    refine stamp_bound hb hp hj ?_
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact (H.short_iff.mp hx).2
  have hn := population_pos d
  apply le_of_sq_le_sq _ (by positivity)
  refine (H.bias_bound b j).trans ?_
  have ht : (((H.short b j).image H.label).card : ℝ) ≤ 2^j := by exact_mod_cast hu
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 2^(j+2*a)*(population d * 2^d) := by
      rw [pow_add,mul_comm 2 a,pow_mul]; ring
    _ ≤ 2^d * (population d * 2^d) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
    _ = _ := by rw [population_eq]; ring

theorem pressure (hb : Fintype.card α < 2^b) (hp : 0 < b) (hj : 0 < j)
    (ha : j+2*a ≤ d) (c : Point d → ℕ)
    (hc : ∀ z, H.valid z → b*(H.label z).2.length ≤ c z) :
    ∑ z, (j : ℝ) * (H.gain z - 1 / 2^a) ≤ ∑ z, (c z : ℝ) := by
  let A := H.short b j
  let B := univ.filter (fun z => ¬ (H.valid z ∧ b*(H.label z).2.length < j))
  have he : (∑ z ∈ A, H.gain z) + ∑ z ∈ B, H.gain z = ∑ z, H.gain z :=
    sum_filter_add_sum_filter_not _ _ _
  have hu : (∑ z, H.gain z) - population d / 2^a ≤ ∑ z ∈ B, H.gain z := by
    rw [← he]
    exact sub_le_iff_le_add.mpr ((add_comm _ _).le.trans
      (add_le_add_right (H.short_bias hb hp hj ha) _))
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one_div]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun z => (c z : ℝ)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  intro z hz
  by_cases h : H.valid z
  · have hw : j ≤ b*(H.label z).2.length := not_lt.mp fun h' => (mem_filter.mp hz).2 ⟨h,h'⟩
    rw [gain,ite_eq_left h]
    exact (mul_le_of_le_one_right (by positivity) (score_le _ _)).trans
      (Nat.cast_le.mpr (hw.trans (hc z h)))
  rw [gain,ite_eq_right h,mul_neg_one]
  exact (neg_nonpos.mpr (Nat.cast_nonneg j)).trans (Nat.cast_nonneg _)

end Records


end Coins

end QGCT.Catalog.Split
