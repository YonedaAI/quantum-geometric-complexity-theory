module

public import QGCT.Spans.Potential

/-!
# Expected gain in the potential under a random new direction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem pointwise_step (r : Row n) (k d : ℕ) (C : Code n) (g : BooleanFunction n) :
    score k d r C + reward k r * (if ¬ C.Fits r.points g then 1 else 0) ≤
      score k d r (extend C g) + weightAt d C r.points * gain r C g := by
  have hn : (depth C r.points:ℝ) + (if ¬ C.Fits r.points g then 1 else 0) ≤
      depth (extend C g) r.points := by
    split
    · rename_i h
      exact_mod_cast deeper h
    rw [add_zero]
    exact_mod_cast depth_mono r.points (retain C g)
  have hh := mul_le_mul_of_nonneg_right hn (reward_pos k r)
  have hu := mul_le_mul_of_nonneg_right (wt_mono d r.points (retain C g))
    (unpaid_pos r (extend C g))
  have he : unpaid r C = unpaid r (extend C g) + gain r C g := by unfold unpaid gain; ring
  unfold score
  rw [he]
  linarith only [hh,hu]

theorem mean_step {α : Type*} [Fintype α] (μ : Law α) (a : α → BooleanFunction n)
    (r : Row n) (k d : ℕ) (C : Code n) :
    score k d r C + reward k r * μ.prob (fun y => ¬ C.Fits r.points (a y)) ≤
      μ.mean (fun y => score k d r (extend C (a y))) +
        weightAt d C r.points * μ.mean (fun y => gain r C (a y)) := by
  have hh := μ.mono (fun y => pointwise_step r k d C (a y))
  rw [μ.add,μ.const,μ.scale,μ.add,μ.scale] at hh
  refine le_trans ?_ hh
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (reward_pos _ _)
  unfold Law.prob
  apply Law.mono
  intro y
  by_cases h : C.Fits r.points (a y) <;> simp [h]

theorem step_credit (r : Row n) (hk : ∀ y, Room m r (extend C (candidate y)))
    (hp : 0 < k) (d : ℕ) :
    score k (d+1) r C + (score k (d+1) r C - score k d r C) / (64*k) ≤
      (test n (d+1)).mean (fun y => score k (d+1) r (extend C (candidate y))) +
        audit m (d+1) r C := by
  refine le_trans ?_ ((mean_step (test n (d+1)) candidate r k (d+1) C).trans
    (add_le_add le_rfl ?_))
  · apply add_le_add le_rfl
    by_cases ha : active (d+1) C r.points
    · refine (div_le_div_of_nonneg_right (score_diff r k ha) (by positivity : 0 ≤ 64*(k:ℝ))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (growth_rate ha) (reward_pos k r))
      unfold reward
      exact le_of_eq (by ring)
    apply le_trans _ (mul_nonneg (reward_pos _ _) (Law.pr_nonneg _ _))
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    unfold score
    rw [wt_zero ha,zero_mul,add_zero,sub_add_eq_sub_sub,sub_self]
    exact sub_nonpos.mpr (mul_nonneg (wt_pos _ _ _) (unpaid_pos _ _))
  by_cases ha : active (d+1) C r.points
  · refine le_trans ?_ (audit_covers r hk ha)
    exact mul_le_of_le_one_left (Law.nonneg _ fun _ => gain_pos _ _ _) (wt_le _ _ _)
  rw [wt_zero ha,zero_mul]
  exact audit_pos _ _ _ _

end QGCT.Spans
