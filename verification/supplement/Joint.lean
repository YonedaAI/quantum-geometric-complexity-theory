module

public import QGCT.Supplement.Compact
public import QGCT.Supplement.Pool
public import QGCT.Supplement.Threshold
public import QGCT.Supplement.Five

/-!
# Two cuts and the prefix of the SAT table

The test at length 118 uses blocks of five independently chosen bits.
Cutting at a fixed zero and at a fixed one charges disjoint instructions.
Each cut counts both directions, so the previous estimate on all possible
state transformations can be replaced by four small integers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
open scoped Classical BigOperators
open Finset

namespace QGCT.Later

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Catalog.Split
open QGCT.Transit (pool limited)
variable {i n m : ℕ}

theorem thresholds :
    cutoff sat 0 < cutoff sat 2 ∧ cutoff sat 2 < cutoff sat 4 ∧
    cutoff sat 4 < 2^397 ∧ 2^397 ≤ cutoff sat 5 ∧ cutoff sat 5 < 2^493 :=
  ⟨first_increase,second_increase,Fourth.through_four,FixedWidth.lower,AfterRelease.through_five⟩

theorem four (K : Type*) [Field K] (hn : 2^493 ≤ n) (hm : 5 ≤ m) :
    4 ≤ (grid sat n m K).rank :=
  FixedWidth.rank_four K (AfterRelease.through_five.le.trans hn) hm

/-- Both directions must carry information across each cut. -/
theorem narrow_cut {l r : ℕ} (h : Compact.feasible 5 l r) : 4 ≤ l+r ∧ (2 ≤ r ∨ 5 ≤ l+r) := by
  unfold Compact.feasible at h
  constructor
  · by_contra! hf
    have hl : l ≤ 3 := by omega
    have hr : r ≤ 3 := by omega
    interval_cases l <;> interval_cases r <;> omega
  · by_contra! hf
    have hl : l ≤ 4 := by omega
    have hr : r ≤ 1 := by omega
    interval_cases l <;> interval_cases r <;> omega

theorem limited_cost (h : Matches sat 118 i) (hl : limited (descAt i))
    (hp : (pool (descAt i)).card ≤ 28) : 564 ≤ (Ladner.word i).length := by
  have hh := restrict sat 118 h (by decide : 4 ≤ 118)
  have ht := (Nat.mul_le_mul_right (span 5 0+2)
    (show 2*(pool (descAt i)).card+3 ≤ 60 by omega)).trans
    (Fourth.saturation hh (by decide))
  obtain ⟨l,r,L,R,h₁,h₂,hw⟩ := Compact.joint_limit h hl (by decide) ht
  have hs := narrow_cut h₁
  have hs' := narrow_cut h₂
  omega

theorem limited_fails (hi : i+1 < 2^493) (hl : limited (descAt i)) :
    ¬ Matches sat 118 i := by
  intro h
  have hh := restrict sat 118 h (by decide : 4 ≤ 118)
  have hp := FinerPool.medium hi hh
  have hlen := limited_cost h hl (hp.trans (by decide))
  exact hi.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 493 ≤ (Ladner.word i).length)).trans
    (Ladner.two_pow_length_word_le i))

end QGCT.Later
