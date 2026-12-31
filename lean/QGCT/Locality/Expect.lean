module

public import QGCT.Locality.Collisions

/-!
# A single linear map for a weighted family of rows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Cslib.BitString.LinearHash
open scoped BigOperators

theorem residue_expect (R : Finset (BitString n)) (m : ℕ) :
    (𝔼 H : Fin m → BitString n, ((residue (hash H) R).card:ℝ)) ≤
      (R.card:ℝ)^2 / 2^m := by
  have hp := expect_card_collisions_le (m := m) R.offDiag
    (fun _ h => (mem_offDiag.mp h).2.2)
  have hh : R.offDiag ⊆ R ×ˢ R := fun p h => mem_product.mpr
    ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  have hc := card_le_card hh
  rw [card_product,← sq] at hc
  refine le_trans ?_ (hp.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hc : (R.offDiag.card : ℝ) ≤ (R.card:ℝ)^2) (by positivity)))
  apply expect_le_expect
  intro H _
  exact Nat.cast_le.mpr (card_image_le (f := Prod.fst) (s := pairs (hash H) R))

variable {I : Type*} (w : I → ℝ) (J : Finset I) (R : I → Finset (BitString n))

def mass (w : I → ℝ) (J : Finset I) := ∑ i ∈ J, w i

theorem choose_hash (m : ℕ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i ∈ J, (R i).card ≤ k) :
    ∃ H : Fin m → BitString n,
      (∑ i ∈ J, w i * (residue (hash H) (R i)).card) ≤
        mass w J * ((k:ℝ)^2 / 2^m) := by
  suffices (𝔼 H : Fin m → BitString n, ∑ i ∈ J, w i * (residue (hash H) (R i)).card) ≤
      mass w J * ((k:ℝ)^2 / 2^m) by
    obtain ⟨H,_,hh⟩ := exists_le_of_expect_le univ_nonempty this
    exact ⟨H,hh⟩
  rw [expect_sum_comm,mass,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact (residue_expect (R i) m).trans (by gcongr; exact hR i hi)

theorem keep (m l : ℕ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i ∈ J, (R i).card ≤ k) :
    ∃ (H : Fin m → BitString n) (T : Finset I), T ⊆ J ∧
      (∀ i ∈ T, (residue (hash H) (R i)).card ≤ l) ∧
      (2:ℝ)^m * (l+1) * (mass w J - mass w T) ≤ (k:ℝ)^2 * mass w J := by
  obtain ⟨H,hh⟩ := choose_hash w J R m hw hR
  let T := J.filter fun i => (residue (hash H) (R i)).card ≤ l
  have ht : T ⊆ J := filter_subset _ _
  refine ⟨H,T,ht,fun _ hi => (mem_filter.mp hi).2,?_⟩
  have hc : ((l:ℝ)+1) * (mass w J - mass w T) ≤
      ∑ i ∈ J, w i * (residue (hash H) (R i)).card := by
    rw [mass,mass,← sum_sdiff ht,add_sub_cancel_right,mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i _ _ => mul_nonneg (hw i) (Nat.cast_nonneg _)))
    intro i hi
    have h := mem_sdiff.mp hi
    have hs : l < (residue (hash H) (R i)).card :=
      lt_of_not_ge fun he => h.2 (mem_filter.mpr ⟨h.1,he⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (hw i)
  have hu := hc.trans hh
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  rwa [mul_assoc,mul_comm,mul_comm ((k:ℝ)^2)]

end QGCT.Locality
