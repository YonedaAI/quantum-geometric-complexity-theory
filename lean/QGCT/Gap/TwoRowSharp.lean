module

public import QGCT.Gap.GatherArithmetic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The sharp two-row saving is 3/2

Neither an arbitrary output pool nor any finite batch attains the
supremum. Single Boolean outputs and explicit finite batches approach
it. The very same sequence exhibits failures of upward rounding.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter Topology

def saving {n : ℕ} (S : Pool n) : ℝ := profileCost 2 S - invariantRate 2 S

def batchSaving {n : ℕ} (S : Pool n) (N : ℕ) : ℝ :=
  profileCost 2 S - (invariantCost 2 S N : ℝ)/N

theorem saving_lt {n : ℕ} (S : Pool n) : saving S < 3/2 := by
  unfold saving
  linarith only [two_row_saving S]

theorem batchSaving_le {n N : ℕ} (S : Pool n) (hN : 0 < N) :
    batchSaving S N ≤ saving S := by
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact invariantCost_lower 2 S N

namespace ManyCopies

theorem scale (r : ℕ) : 32*2^r = 2^(r+5) := by
  rw [pow_add,mul_comm]
  rfl

theorem exact_family (r : ℕ) :
    profileCost 2 {target (2^r)} = r+8 ∧
    ⌈invariantRate 2 {target (2^r)}⌉₊ = r+7 := by
  have h₁ := one_exact (by positivity) (scale r)
  have h₂ := rounded (by positivity) (scale r)
  omega

theorem finite_family (r : ℕ) :
    batchSaving {target (2^r)} (2*2^r) = 3/2 - 1/(2*(2:ℝ)^r) := by
  simpa [batchSaving] using finite_saving (by positivity) (scale r)

theorem finite_saving_tendsto :
    Tendsto (fun r : ℕ => batchSaving {target (2^r)} (2*2^r)) atTop (𝓝 (3/2)) := by
  simp only [finite_family]
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have h := ((h₀.div_const 2).const_sub (3/2))
  norm_num at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  ring

theorem saving_tendsto :
    Tendsto (fun r : ℕ => saving {target (2^r)}) atTop (𝓝 (3/2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le finite_saving_tendsto tendsto_const_nhds
  · exact fun _ => batchSaving_le _ (by positivity)
  exact fun _ => (saving_lt _).le

end ManyCopies

theorem two_row_singleton_sharp :
    IsLUB {x : ℝ | ∃ (n : ℕ) (f : BooleanFunction n), saving {f} = x} (3/2) := by
  constructor
  · rintro _ ⟨_,f,rfl⟩
    exact (saving_lt {f}).le
  exact fun _ h => le_of_tendsto' ManyCopies.saving_tendsto
    (fun r => h ⟨_,ManyCopies.target (2^r),rfl⟩)

theorem two_row_sharp :
    IsLUB {x : ℝ | ∃ (n : ℕ) (S : Pool n), saving S = x} (3/2) := by
  constructor
  · rintro _ ⟨_,S,rfl⟩
    exact (saving_lt S).le
  exact fun _ h => two_row_singleton_sharp.2 (fun _ ⟨n,f,he⟩ => h ⟨n,{f},he⟩)

theorem two_row_finite_sharp :
    IsLUB {x : ℝ | ∃ (n : ℕ) (f : BooleanFunction n) (N : ℕ), 0 < N ∧
      batchSaving {f} N = x} (3/2) := by
  constructor
  · rintro _ ⟨_,f,N,hN,rfl⟩
    exact (batchSaving_le {f} hN).trans (saving_lt _).le
  exact fun _ h => le_of_tendsto' ManyCopies.finite_saving_tendsto
    (fun r => h ⟨_,ManyCopies.target (2^r),2*2^r,by positivity,rfl⟩)

end QGCT.Gap.Slices
