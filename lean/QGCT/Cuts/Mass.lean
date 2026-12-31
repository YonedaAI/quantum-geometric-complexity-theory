module

public import QGCT.Cuts.Level

/-!
# The chosen size costs a factor of at most four times the mean plus two
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

variable [Fintype X] {R : Finset X} {k i : ℕ}

theorem modes (ν : Law Bool) (hu : ν.wt true < 1) (hR : R.card = k)
    (he : k * ν.wt true = (i:ℝ)) (hi : i < k) :
    1 ≤ (4*i+2:ℝ) * binom (ν.wt true) k i := by
  let μ := coins X ν
  let Y (b : X → Bool) := (R ∩ randomSet b).card
  let P := fun b => Y b ≤ 2*i
  have hm : μ.mean (fun b => (Y b:ℝ)) = i := by
    unfold μ Y
    rw [expected_size,hR,he]
  have hl : (2*i+1:ℝ) * μ.prob (fun b => ¬ P b) ≤ i := by
    refine le_trans ?_ hm.le
    exact μ.lower (fun _ => Nat.cast_nonneg _) fun b hb =>
      by exact_mod_cast (show 2*i+1 ≤ Y b from Nat.lt_of_not_ge hb)
  rw [μ.pr_not] at hl
  have hh : 1/2 ≤ μ.prob P := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 2*i+1)]
  have hs : μ.prob P ≤ ∑ _j ∈ range (2*i+1), binom (ν.wt true) k i := by
    have hsub : μ.prob P ≤ μ.prob (fun b => ∃ j ∈ range (2*i+1), Y b = j) :=
      μ.pr_le (fun b hb => ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr hb),rfl⟩)
    refine hsub.trans ((μ.union _ (fun j b => Y b = j)).trans (sum_le_sum ?_))
    intro j _
    unfold μ Y
    rw [level_size,hR]
    exact mode (ν.pos true) hu he hi j
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  push_cast at hs
  linarith

theorem choose_trial (hi : i < k) :
    ∃ ν : Law Bool, ν.wt true < 1 ∧ k * ν.wt true = (i:ℝ) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hi
  have hv : (i:ℝ)/k < 1 := (div_lt_one hk).mpr (by exact_mod_cast hi)
  exact ⟨trial (by positivity) hv.le,hv,mul_div_cancel₀ _ hk.ne'⟩

end QGCT.Cuts
