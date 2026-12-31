module

public import QGCT.Gap.DualBatch

/-!
# A uniform saving below three halves on two rows

For n inputs the saving per copy is at most 3/2−1/floor((n+2)/2).
Self-dual targets save strictly less than one. A loss even after
upward rounding requires both extensions to have exactly one more
inversion than the original system.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h : ℕ} {S : Pool n}

theorem inversion_numerator (h : ℕ) :
    Nat.clog 2 (h+1)*slots h + 1 ≤ level h*slots h + excess h + slots h := by
  have hb := slots_pos h
  by_cases ht : excess h = 0
  · have hl : Nat.clog 2 (h+1) ≤ level h := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      unfold excess at ht
      omega
    have hh := Nat.mul_le_mul_right (slots h) hl
    omega
  have hl : Nat.clog 2 (h+1) ≤ level h+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h+1)).le
  have hh := Nat.mul_le_mul_right (slots h) hl
  rw [Nat.succ_mul] at hh
  omega

theorem inversion_window (S : Pool n) {j : ℕ} (hj : n ≤ j) :
    (inversions S : ℝ) + 1/(slots j : ℝ) ≤ rate (inversionRules n) ∅ S + 1 := by
  let h := decrease (panel S)
  have hh : h ≤ j := (decrease_le_numInputs _).trans hj
  have hl : slots h ≤ slots j := by unfold slots; omega
  have hq : (0 : ℝ) < slots h := Nat.cast_pos.mpr (slots_pos _)
  apply le_trans (add_le_add le_rfl (one_div_le_one_div_of_le hq (Nat.cast_le.mpr hl)))
  rw [inversion_rate_formula (show decrease (panel S) = h by rfl)]
  apply le_of_mul_le_mul_right _ hq
  rw [add_mul,add_mul,div_mul_cancel₀ _ hq.ne',div_mul_cancel₀ _ hq.ne',one_mul]
  unfold inversions
  exact_mod_cast inversion_numerator h

theorem dual_window (S : Pool n) :
    (profileCost 2 S : ℝ)+1/(slots (n+1) : ℝ) ≤
      invariantRate 2 S+1+(asymmetry S : ℝ)/2 := by
  by_cases hs : DualPool S
  · have hh := asymmetry_lower S
    rw [dual_exact hs]
    have hu := inversion_window S (Nat.le_succ n)
    linarith only [hu,hh,Nat.cast_nonneg (α := ℝ) (asymmetry S)]
  have he : (asymmetry S : ℝ) = 1 := by simp [asymmetry,hs]
  have h (a) :
      (profileCost 2 S : ℝ) + 1/(slots (n+1) : ℝ) ≤ invariantRate 2 (dualSystem a S) + 2 := by
    have hh : (profileCost 2 S : ℝ) ≤ (inversions (dualSystem a S) : ℝ)+1 :=
      by exact_mod_cast (dualSystem_comparison a S).2
    have hu := inversion_window (dualSystem a S) le_rfl
    have hl := asymmetry_lower (dualSystem a S)
    linarith only [hu,hl,hh,Nat.cast_nonneg (α := ℝ) (asymmetry (dualSystem a S))]
  linarith only [he,h false,h true,(dual_rates S).2]

theorem two_row_saving (S : Pool n) :
    (profileCost 2 S : ℝ) < invariantRate 2 S + 3/2 := by
  have he : (asymmetry S : ℝ) ≤ 1 := by exact_mod_cast asymmetry_le S
  have hh : (0 : ℝ) < 1/(slots (n+1) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (slots_pos _))
  linarith only [he,hh,dual_window S]

theorem two_row_finite (S : Pool n) (N : ℕ) :
    (N : ℝ)*(profileCost 2 S + 1/(slots (n+1) : ℝ)) ≤
      invariantCost 2 S N + N*(1+(asymmetry S : ℝ)/2) := by
  linarith only [mul_le_mul_of_nonneg_left (dual_window S) (Nat.cast_nonneg (α := ℝ) N),
    invariantCost_lower 2 S N]

theorem rounding_obstruction (h : ⌈invariantRate 2 S⌉₊ < profileCost 2 S) :
    ¬ DualPool S ∧ profileCost 2 S = inversions S+2 ∧
      ∀ a, inversions (dualSystem a S) = inversions S+1 := by
  have hs : ¬ DualPool S := fun hs => h.ne (dual_rounding hs)
  have hu := asymmetry_ceil S
  rw [asymmetry,ite_eq_right hs] at hu
  have hl := (two_row_comparison S).2
  refine ⟨hs,by omega,fun a => ?_⟩
  have hh := Nat.ceil_mono ((dual_rates S).1 a)
  rw [dual_rounding (dualSystem_isDual a S),dual_exact (dualSystem_isDual a S)] at hh
  have ht := (dualSystem_comparison a S).2
  omega

end QGCT.Gap.Slices
