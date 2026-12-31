module

public import QGCT.Gap.SevenLow

/-!
# Two essential seven-bit functions with the same alternating path

On the chain of prefix ones both witnesses alternate from true to
false at every step. This certifies all seven variables essential
and forces decrease four. The cheaper witness attains the exact
inversion-only batch formula at every batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Seven

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

def Alternates (f : BooleanFunction 7) :=
  ∀ k ≤ 7, f (prefixOnes 7 k) = decide (k%2 = 0)

theorem high_path : Alternates (negParity 7) := by
  intro k hk
  rw [negParity,parity_eq_decide_weight,prefix_weight hk]
  apply Bool.eq_iff_iff.mpr
  simp

theorem low_path : Alternates low := by
  intro k hk
  interval_cases k <;> decide

theorem path_uses {f : BooleanFunction 7} (hf : Alternates f) : UsesEveryBit f := by
  intro i
  have he : Function.update (prefixOnes 7 i.val) i (!(prefixOnes 7 i.val i)) =
      prefixOnes 7 (i.val+1) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [prefixOnes]
    rw [Function.update_of_ne h]
    have hh : j.val ≠ i.val := fun he => h (Fin.ext he)
    simp [prefixOnes]
    omega
  refine ⟨prefixOnes 7 i.val,?_⟩
  rw [he,hf _ i.isLt,hf _ i.isLt.le]
  by_cases h : i.val%2 = 0
  · simp [h,show ¬ (i.val+1)%2 = 0 by omega]
  simp [h,show (i.val+1)%2 = 0 by omega]

theorem path_decrease {f : BooleanFunction 7} (hf : Alternates f) :
    decrease (panel {f}) = 4 := by
  apply le_antisymm (scalar_decrease_le f)
  let u : Input → Input := fun x => prefixOnes 7 (BitString.weight x)
  have hm : Monotone u := by
    intro x y h i
    have hh := BitString.monotone_weight h
    simp [u,prefixOnes,Bool.le_iff_imp]
    omega
  have he (x : Input) : f (u x) = negParity 7 x := by
    rw [show f (u x) = _ from hf _ (BitString.weight_le_length x),negParity,parity_eq_decide_weight]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [← neg_decrease 7]
  exact relabel_le _ _ u hm (fun x y _ h => by rw [he,he] at h; exact h)

theorem low_one : profileCost 2 {low} = 3 := by
  rw [two_row_single,ite_eq_left low_dual,inversions,path_decrease low_path]
  decide

theorem low_rate : invariantRate 2 {low} = 5/2 := by
  apply le_antisymm
  · have hh := invariantCost_lower 2 {low} 2
    have ht : (invariantCost 2 {low} 2 : ℝ) ≤ 5 := by exact_mod_cast low_upper
    norm_num at hh
    linarith only [hh,ht]
  have hh : rate (inversionRules 7) ∅ {low} = 5/2 := by
    rw [inversion_rate_formula (path_decrease low_path)]
    norm_num [show level 4 = 2 by decide,show slots 4 = 2 by decide,show excess 4 = 1 by decide]
  rw [← hh]
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (asymmetry_lower _)

theorem low_even_upper (m : ℕ) : invariantCost 2 {low} (m*2) ≤ m*5 := by
  have hr := (cost_spec (profile_access 7 2 1 0) {low} 2).smul m
  rw [← mul_nsmul,← mul_nsmul,Nat.mul_comm 2 m] at hr
  exact (cost_le hr).trans (Nat.mul_le_mul_left _ low_upper)

theorem low_batch (N : ℕ) : invariantCost 2 {low} N = N*2+N ⌈/⌉ 2 := by
  have hh := invariantCost_lower 2 {low} N
  rw [low_rate] at hh
  have ht : N*5 ≤ 2*invariantCost 2 {low} N := by
    have : (N:ℝ)*5 ≤ 2*invariantCost 2 {low} N := by linarith only [hh]
    exact_mod_cast this
  rw [Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨m,h⟩ : ∃ m, N = m*2 ∨ N = m*2+1 := ⟨N/2,by omega⟩
  have hm := low_even_upper m
  rcases h with rfl | rfl
  · omega
  have hl : invariantCost 2 {low} (m*2+1) ≤ invariantCost 2 {low} (m*2)+invariantCost 2 {low} 1 :=
    cost_subadd (profile_access 7 2 1 0) _ _ _
  rw [invariant_one,low_one] at hl
  omega

end QGCT.Gap.Slices.Seven
