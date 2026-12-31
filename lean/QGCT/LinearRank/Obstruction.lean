module

public import QGCT.LinearRank.Recovery
public import QGCT.LinearRank.Split

/-!
# Incompatible inequalities for the six-bit experiment

We compare three splittings of a fair bit. The first controls the rank
at bias one quarter from above. The second bounds the rank at bias one
eighth from below. The third, using the masks, constrains them jointly.
Eliminating the two biased ranks gives a numerical additivity defect.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank.Symmetric

open scoped Classical

variable {p : Rank Bit} {b τ : ℝ} (s : Symmetric p) (g : GateBound p b)
  (i : ∀ X Y, p.andOrGap X Y ≤ τ)

include s g

theorem quarter_upper :
    joint p quarter₁ ≤ p.value {quarter₁} + 2 * p.value {eighth} + b := by
  have hu : p.value {U quarter₁} = p.value {eighth} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  let f := meet (neg x₁) (meet x₂ x₃)
  have hf : p.value {f} = p.value {eighth} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have hw : p.value {W quarter₁} = p.value {join quarter₁ f} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have hg := g.join_le ∅ quarter₁ f
  simp only [Rank.gain_empty] at hg
  exact (p.subadd {U quarter₁} {W quarter₁}).trans (by linarith)

theorem eighth_rank_lower :
    2 * marginal p - p.value {quarter₁} - defect p - 8 * b ≤ 4 * p.value {eighth} := by
  linarith [s.quarter_upper g, s.quarter_lower g]

include i

theorem quarter_rank_upper_slack :
    4 * p.value {quarter₁} ≤ 3 * marginal p + 7 * defect p + 39 * b + 2 * τ := by
  have h₁ : p.value {meet x₁ x₃} = p.value {quarter₁} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have h₂ : p.value {neg (join x₁ x₃)} = p.value {quarter₁} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have h₃ : p.value ({meet x₁ x₃} ∪ {neg (join x₁ x₃)}) = joint p x₃ := by
    apply s.pair
    rintro ⟨(_|_), (_|_)⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have h := s.fair_info_slack g i
  rw [Rank.info, h₁, h₂, h₃] at h
  linarith [s.split_fair_upper g]

theorem eighth_upper_slack : joint p eighth ≤ p.value extremes + 3 * defect p + 14 * b + τ := by
  have h₁ : p.value {U eighth} = p.value {low} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  have h₂ : p.value {W eighth} = p.value {high} := by
    apply s.single
    rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide
  apply (p.subadd {U eighth} {W eighth}).trans
  rw [h₁, h₂]
  have h := s.quarter_info_slack g i
  unfold Rank.info at h
  unfold extremes
  linarith

theorem quarter_rank_lower_slack :
    11 * marginal p + 4 * p.value {eighth} - 31 * defect p - 488 * b - 8 * τ ≤
      16 * p.value {quarter₁} := by
  linarith [s.eighth_lower g, s.eighth_upper_slack g i, s.extremes_upper g]

/-- The local two-function tests suffice, and their additive slack
contributes at most 66 times the slack to the final bound. -/
theorem obstruction_slack : marginal p ≤ 247 * defect p + 2647 * b + 66 * τ := by
  linarith [s.quarter_rank_upper_slack g i, s.eighth_rank_lower g, s.quarter_rank_lower_slack g i]

omit i

/-- A nearly additive, symmetric Ingleton polymatroid on six independent
bits has marginal rank controlled by the single-gate allowance. -/
theorem obstruction (h : p.Ingleton) : marginal p ≤ 247 * defect p + 2647 * b := by
  simpa only [mul_zero, add_zero] using s.obstruction_slack g
    (fun X Y => h.approx {meet X Y} {join X Y} {X} {Y})

end QGCT.LinearRank.Symmetric
