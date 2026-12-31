module

public import QGCT.Consistency.Window

/-!
# A lower bound at a cut after arbitrary column restriction

Only valid short records use discrepancy. Invalid outputs continue to
give a negative contribution, and valid long records pay the full
charge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {α : Type} [Fintype α] {a : ℕ}
  (H : Records d α)

omit [Fintype α] in
theorem short_cells (Y : Finset (BitString d)) (b j : ℕ) :
    (restrict Y H).short b j ⊆ cells Y :=
  fun _ hz => ((restrict Y H).short_iff.mp hz).1.2

theorem short_sum (hb : Fintype.card α < 2^b) (hp : 0 < b)
    (hj : 0 < j) (hy : 2^(j+2*a) ≤ Y.card) :
    (∑ z ∈ (restrict Y H).short b j, H.gain z) ≤ volume Y / 2^a := by
  let K := restrict Y H
  have hh (z : Point d) (hz : z ∈ K.short b j) : H.gain z = K.gain z := by
    have hu := (K.short_iff.mp hz).1
    rw [Records.gain,Records.gain,ite_eq_left hu,ite_eq_left hu.1]
    rfl
  have hc : ((K.short b j).image K.label).card ≤ 2^j := by
    refine stamp_bound hb hp hj ?_
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact (K.short_iff.mp hx).2
  rw [sum_congr rfl hh]
  exact estimate hy (short_cells H Y b j) ((K.bias_bound b j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)))

theorem pressure (hb : Fintype.card α < 2^b) (hp : 0 < b)
    (hj : 0 < j) (hy : 2^(j+2*a) ≤ Y.card) (c : Point d → ℕ)
    (hc : ∀ z, H.valid z → b*(H.label z).2.length ≤ c z) :
    ∑ z ∈ cells Y, (j : ℝ)*(H.gain z - 1/2^a) ≤ ∑ z ∈ cells Y, (c z : ℝ) := by
  let A := (restrict Y H).short b j
  have hs : A ⊆ cells Y := short_cells H Y b j
  have hu : (∑ z ∈ cells Y, H.gain z) - volume Y/2^a ≤ ∑ z ∈ cells Y \ A, H.gain z := by
    rw [← sum_sdiff (f := H.gain) hs]
    exact sub_le_iff_le_add.mpr (add_le_add_right (short_sum H hb hp hj hy) _)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun z => (c z : ℝ)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity))
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  by_cases hv : H.valid z
  · have hw : j ≤ b*(H.label z).2.length := not_lt.mp fun hw =>
      hn ((restrict Y H).short_iff.mpr ⟨⟨hv,hz⟩,hw⟩)
    rw [Records.gain,ite_eq_left hv]
    exact (mul_le_of_le_one_right (by positivity) (score_le _ _)).trans
      (Nat.cast_le.mpr (hw.trans (hc z hv)))
  rw [Records.gain,ite_eq_right hv,mul_neg_one]
  exact (neg_nonpos.mpr (Nat.cast_nonneg j)).trans (Nat.cast_nonneg _)


end Panel

end QGCT.Consistency
