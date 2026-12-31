module

public import QGCT.Torsion.Cycle

/-!
# Strict spectral descent until the first missing level
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion Module

namespace QGCT.Blocks

variable (s : Bool) (i : ℕ)

theorem decreases (d k : ℕ) :
    multiplier (d+1) (frequency k) ≤ multiplier d (frequency k) := by
  rw [multiplier,prod_range_succ]
  exact mul_le_of_le_one_right (bounds k d).1
    ((sub_le_self _ (freq_nonneg _)).trans (freq_lt _).le)

theorem fall : Antitone (reading s i) := by
  apply antitone_nat_of_succ_le
  intro d
  have h := hasSum_le (fun j => mul_le_mul_of_nonneg_left
      (decreases d (level s i (word j))) (mass_pos j).le)
    (read (data s i) (d+1)) (read (data s i) d)
  rw [read_eq,read_eq]
  linarith

variable {i} {A : Set Word}

theorem drop {d : ℕ} (h : d ∈ band s i) :
    reading s i (d+1) < reading s i d := by
  obtain ⟨w,hw⟩ := h
  have he : sample s i (index w) = frequency d := by rw [sample,word_index,hw]
  have ht := hasSum_lt (fun j => mul_le_mul_of_nonneg_left
      (decreases d (level s i (word j))) (mass_pos j).le)
    (i := index w) (by
      change mass _ * multiplier _ (sample s i (index w)) <
          mass _ * multiplier _ (sample s i (index w))
      rw [he,vanishes (Nat.lt_succ_self d),mul_zero]
      exact mul_pos (mass_pos _) (positive le_rfl))
    (read (data s i) (d+1)) (read (data s i) d)
  rw [read_eq,read_eq]
  linarith

theorem distinct {r : ℕ} (h : ∀ d, d+1 < r → d ∈ band s i) :
    Function.Injective (fun j : Fin r => reading s i j) := by
  apply StrictAnti.injective
  intro a b hab
  exact ((fall s i) (show a.val+1 ≤ b.val from hab)).trans_lt
    (drop s (h _ (lt_of_le_of_lt hab b.isLt)))

theorem stationary (hi : Decides i A) {d : ℕ} (h : d ∉ band s i) :
    ∀ j, d ≤ j → reading s i j = reading s i d := by
  intro j hj
  rw [(absent s hi).mpr h]
  exact (absent s hi).mpr fun hm => h (hi.initial hm hj)

theorem break_point (hi : Decides i A) (he : Easy s A) :
    ∃ d : ℕ, (∀ j < d, j ∈ band s i) ∧ d ∉ band s i := by
  have hn : ¬ ∀ d, d ∈ band s i := mt hi.unbounded_iff.mpr (not_not.mpr he)
  have hx := not_forall.mp hn
  exact ⟨Nat.find hx,fun _ hj => not_not.mp (Nat.find_min hx hj),Nat.find_spec hx⟩

end QGCT.Blocks
