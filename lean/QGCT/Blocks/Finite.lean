module

public import QGCT.Blocks.Boundary

/-!
# Exact dimensions from finite rational records

The number of positive amplitudes is the maximum of the observed
levels plus one. The empty record has no positive amplitude.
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

def highest (z : ℕ → ℕ) (M : ℕ) := (range M).sup (fun j => z j + 1)

def report (levels : List ℕ) (L : ℕ) :=
  min (2*L+1) (4*(highest (fun j => levels[j]?.getD 0) levels.length + 1))

def approx (z : ℕ → ℕ) (M d : ℕ) := (amplitude z M d : ℝ)

variable (z : ℕ → ℕ) (M : ℕ)

theorem meets_iff (d : ℕ) : Meets z M d ↔ d < highest z M := by
  rw [Meets,highest,Finset.lt_sup_iff]
  simp only [mem_range,Nat.lt_succ_iff]

theorem approximation_falls {d : ℕ} (h : d < highest z M) :
    approx z M (d+1) < approx z M d := by
  obtain ⟨j,hj,hk⟩ := (meets_iff z M d).mpr h
  rw [approx,approx,cast_amplitude,cast_amplitude]
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (decreases d (z i)) (mass_pos i).le)
  refine ⟨j,mem_range.mpr hj,mul_lt_mul_of_pos_left ?_ (mass_pos j)⟩
  rw [multiplier,prod_range_succ]
  exact mul_lt_of_lt_one_right (positive hk)
    ((sub_le_self _ (freq_nonneg d)).trans_lt (freq_lt _))

theorem approximation_zero {d : ℕ} (h : highest z M ≤ d) : approx z M d = 0 := by
  rw [approx,Rat.cast_eq_zero]
  by_contra hn
  exact h.not_gt ((meets_iff z M d).mp ((Torsion.nonzero _ _ _).mp hn))

theorem approximation_unique :
    Function.Injective (fun j : Fin (highest z M+1) => approx z M j) := by
  have hh : Antitone (approx z M) := by
    apply antitone_nat_of_succ_le
    intro k
    rcases lt_or_ge k (highest z M) with h|h
    · exact (approximation_falls z M h).le
    rw [approximation_zero z M h,approximation_zero z M (h.trans (Nat.le_succ _))]
  apply StrictAnti.injective
  intro i j hij
  exact (hh (show i.val+1 ≤ j.val from hij)).trans_lt
    (approximation_falls z M (by omega))

theorem approximation_complete (j : ℕ) :
    ∃ a : Fin (highest z M+1), approx z M j = approx z M a := by
  rcases le_total j (highest z M) with hj|hj
  · exact ⟨⟨j,by omega⟩,rfl⟩
  refine ⟨⟨highest z M,by omega⟩,?_⟩
  rw [approximation_zero z M hj,approximation_zero z M (le_refl _)]

theorem finite_dimension (L : ℕ) :
    size (clocks (approx z M)) L = min (2*L+1) (4*(highest z M+1)) :=
  dimension (inside z M) (fun a : Fin (highest z M+1) => a.val)
    (approximation_unique z M) (approximation_complete z M) L

theorem report_exact (levels : List ℕ) (L : ℕ) :
    report levels L = size (clocks (fun j => (compute levels j : ℝ))) L :=
  (finite_dimension (fun j => levels[j]?.getD 0) levels.length L).symm

end QGCT.Blocks
