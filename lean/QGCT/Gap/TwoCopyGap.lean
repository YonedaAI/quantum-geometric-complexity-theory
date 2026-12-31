module

public import QGCT.Gap.TwoCopyPaths

/-!
# A strict failure of upward rounding on one Boolean output

The explicit 68-bit target has two-row profile cost seven and
two-copy cost twelve. The ceiling of its greatest normalized
invariant submodular price is six. The rounding loss of one is
therefore sharp even for a singleton.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.TwoCopy

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

theorem rank_before (a : Bool) (i : ℕ) (hi : i ≤ 32) :
    i ≤ decreaseTo (panel {dualWire a target}) (before a i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hr := isDescentRank_decreaseTo (panel {dualWire a target})
    have h₁ := before_le_after a i
    have he : decreaseTo (panel {dualWire a target}) (before a i) <
        decreaseTo (panel {dualWire a target}) (after a i) := by
      apply (hr.monotone h₁).lt_of_ne
      intro h
      have hu := panel_le.mp (hr.preserves_eq h₁ h) _ (Set.mem_singleton (dualWire a target))
      obtain ⟨hx,hy⟩ := drop a (i := i) hi
      exact Bool.false_ne_true (hy.symm.trans (hu hx))
    exact (Nat.succ_le_of_lt ((ih (by omega)).trans_lt he)).trans (hr.monotone (after_le_before a i))

theorem extension_lower (a : Bool) : 6 ≤ inversions {dualWire a target} := by
  have hs : 32 ≤ decrease (panel {dualWire a target}) :=
    (rank_before a 32 le_rfl).trans (decreaseTo_le_decrease _ _)
  by_contra! hh
  have hl : Nat.clog 2 (decrease (panel {dualWire a target})+1) ≤ 5 := by
    unfold inversions at hh
    omega
  rw [Nat.clog_le_iff_le_pow (by decide)] at hl
  omega

theorem one_lower : 7 ≤ profileCost 2 {target} := by
  rw [two_row_single,ite_eq_right target_nondual]
  exact Nat.add_le_add_left (le_min (extension_lower false) (extension_lower true)) _

theorem rate_upper : invariantRate 2 {target} ≤ 6 := by
  have hl := invariantCost_lower 2 {target} 2
  have hu : (invariantCost 2 {target} 2 : ℝ) ≤ 12 := by exact_mod_cast two_upper
  norm_num at hl
  linarith only [hl,hu]

theorem ceiling : ⌈invariantRate 2 {target}⌉₊ = 6 := by
  have hu : ⌈invariantRate 2 {target}⌉₊ ≤ 6 := Nat.ceil_le.mpr (by exact_mod_cast rate_upper)
  have hl := (two_row_rounding {target}).2
  have he := one_lower
  omega

theorem one_exact : profileCost 2 {target} = 7 := by
  have hl := (two_row_rounding {target}).2
  rw [ceiling] at hl
  exact le_antisymm hl one_lower

theorem rate_lower : 11/2 < invariantRate 2 {target} := by
  have hh := two_row_saving {target}
  rw [one_exact] at hh
  norm_num at hh
  linarith

theorem two_exact : invariantCost 2 {target} 2 = 12 := by
  have hl := invariantCost_lower 2 {target} 2
  norm_num at hl
  have hu : (11 : ℝ) < invariantCost 2 {target} 2 := by linarith only [hl,rate_lower]
  have hh : 11 < invariantCost 2 {target} 2 := by exact_mod_cast hu
  exact le_antisymm two_upper hh

theorem rounding_gap :
    profileCost 2 {target} = 7 ∧ invariantCost 2 {target} 2 = 12 ∧
    11/2 < invariantRate 2 {target} ∧ invariantRate 2 {target} ≤ 6 ∧
    ⌈invariantRate 2 {target}⌉₊ + 1 = profileCost 2 {target} :=
  ⟨one_exact,two_exact,rate_lower,rate_upper,by rw [ceiling,one_exact]⟩

end QGCT.Gap.Slices.TwoCopy
