module

public import QGCT.LinearRank.Sampling
public import QGCT.LinearRank.Obstruction

/-!
# Stationary ranks have small mean

Condition on successively longer prefixes of the six sampled columns.
The five nontrivial conditional gains telescope. The total loss at a
stationary background is bounded by one half of the amount needed by
the obstruction, which lets us absorb the defect term.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical

namespace Exchange

def bit₂ : Exchange x₂ {x₁} where
  put x t := (((x.1.1.1, t), x.1.2), x.2)
  read _ _ := rfl
  undo _ _ := rfl
  fixed := by rintro f (rfl : f = x₁) x t; rfl

def bit₃ : Exchange x₃ first where
  put x t := ((x.1.1, (t, x.1.2.2)), x.2)
  read _ _ := rfl
  undo _ _ := rfl
  fixed := by
    intro f hf x t
    simp only [first, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> rfl

def bit₄ : Exchange x₄ (first ∪ {x₃}) where
  put x t := ((x.1.1, (x.1.2.1, t)), x.2)
  read _ _ := rfl
  undo _ _ := rfl
  fixed := by
    intro f hf x t
    simp only [first, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with (rfl | rfl) | rfl <;> rfl

def bit₅ : Exchange x₅ four where
  put x t := (x.1, (t, x.2.2))
  read _ _ := rfl
  undo _ _ := rfl
  fixed := by
    intro f hf x t
    simp only [four, first, second, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with (rfl | rfl) | (rfl | rfl) <;> rfl

def bit₆ : Exchange x₆ (four ∪ {x₅}) where
  put x t := (x.1, (x.2.1, t))
  read _ _ := rfl
  undo _ _ := rfl
  fixed := by
    intro f hf x t
    simp only [four, first, second, Set.mem_union, Set.mem_singleton_iff] at hf
    rcases hf with ((rfl | rfl) | (rfl | rfl)) | rfl <;> rfl

end Exchange

namespace Rank

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p : Rank (Table Ω)}

theorem Stationary.defect_le (h : p.Stationary) :
    494 * defect p.sample ≤ marginal p.sample := by
  have h₂ := p.stationary_step h Exchange.bit₂
  have h₃ := p.stationary_step h Exchange.bit₃
  have h₄ := p.stationary_step h Exchange.bit₄
  have h₅ := p.stationary_step h Exchange.bit₅
  have h₆ := p.stationary_step h Exchange.bit₆
  rw [gain, Set.union_comm] at h₂ h₃ h₄ h₅ h₆
  rw [Set.union_assoc] at h₄ h₆
  have s := p.sample_symm
  have e₁ : p.sample.value {x₁} = marginal p.sample := rfl
  have e₂ : p.sample.value first ≤ 2 * marginal p.sample := s.first_le
  have e₃ : p.sample.value (first ∪ {x₃}) ≤ 3 * marginal p.sample :=
    (p.sample.subadd first {x₃}).trans (by linarith [s.third_bit])
  have e₄ := s.four_le
  have e₅ : p.sample.value (four ∪ {x₅}) ≤ 5 * marginal p.sample :=
    (p.sample.subadd four {x₅}).trans (by linarith [s.fifth_bit])
  unfold defect six third
  simp only [four, first, second] at *
  linarith

theorem Stationary.mean_le_slack (h : p.Stationary) {b τ : ℝ} (g : GateBound p b)
    (i : ∀ X Y, p.andOrGap X Y ≤ τ) : p.mean ≤ 5294 * b + 132 * τ := by
  have he := p.sample_symm.obstruction_slack (p.sample_gates g) (sample_gap i)
  linarith [h.defect_le, p.sample_marginal]

/-- Independent of the number of truth-table rows and of the ambient
dimension in a subspace representation. -/
theorem Stationary.mean_le (h : p.Stationary) {b : ℝ} (g : GateBound p b) (i : p.Ingleton) :
    p.mean ≤ 5294 * b := by
  have he := p.sample_symm.obstruction (p.sample_gates g) (p.sample_ingleton i)
  linarith [h.defect_le, p.sample_marginal]

end Rank

end QGCT.LinearRank
