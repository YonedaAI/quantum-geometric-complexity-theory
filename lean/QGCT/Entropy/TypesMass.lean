module

public import QGCT.Entropy.Types
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Uniform approximation of arbitrary finite probability masses

Give each source point one plus the floor of its scaled mass in copies.
The same copies work for every reading. Normalization cancels this small
padding in the limit, including at atoms of probability zero. Continuity of
the function `x ↦ x log x` supplies convergence of entropy at the boundary.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open scoped Classical BigOperators
open Filter Topology Finset

variable {Ω β : Type*}

/-- Counts on one common replicated source. -/
def copies (p : Ω → ℝ) (k : ℕ) (x : Ω) : ℕ := ⌊(k : ℝ) * p x⌋₊ + 1

abbrev Samples (p : Ω → ℝ) (k : ℕ) := Σ x : Ω, Fin (copies p k x)

instance samples_nonempty [Nonempty Ω] (p : Ω → ℝ) (k : ℕ) : Nonempty (Samples p k) :=
  ⟨⟨Classical.arbitrary Ω, ⟨0, Nat.succ_pos _⟩⟩⟩

theorem tendsto_copies (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (x : Ω) :
    Tendsto (fun k : ℕ => (copies p k x : ℝ) / k) atTop (𝓝 (p x)) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (tendsto_nat_floor_mul_div_atTop (h x)).comp hn
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn
  simpa only [copies, Nat.cast_add, Nat.cast_one, add_div, mul_comm _ (p x), Function.comp_def,
    add_zero] using ht.add hu

variable [Fintype Ω]

theorem sample_card (p : Ω → ℝ) (k : ℕ) :
    Fintype.card (Samples p k) = ∑ x, copies p k x := by
  simp only [Samples, Fintype.card_sigma, Fintype.card_fin]

theorem tendsto_sample_card (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    Tendsto (fun k : ℕ => (Fintype.card (Samples p k) : ℝ) / k) atTop (𝓝 1) := by
  have hu := tendsto_finsetSum (f := fun x k => (copies p k x : ℝ) / k) univ
    (fun x _ => tendsto_copies p h x)
  simpa only [sample_card, Nat.cast_sum, Finset.sum_div, hs] using hu

theorem tendsto_proportion (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (x : Ω) :
    Tendsto (fun k => (copies p k x : ℝ) / Fintype.card (Samples p k)) atTop (𝓝 (p x)) := by
  have ht := (tendsto_copies p h x).div (tendsto_sample_card p h hs) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact div_div_div_cancel_right₀ (show (k : ℝ) ≠ 0 by positivity) _ _

variable [DecidableEq β]

def push (p : Ω → ℝ) (X : Ω → β) (y : β) : ℝ := ∑ x, if X x = y then p x else 0

def entropyWith [Fintype β] (p : Ω → ℝ) (X : Ω → β) : ℝ := shannon (push p X)

theorem sample_count (p : Ω → ℝ) (k : ℕ) (X : Ω → β) (y : β) :
    count (fun a : Samples p k => X a.1) y = ∑ x, if X x = y then copies p k x else 0 := by
  rw [count, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : X x = y <;> simp [hx]

theorem sample_mass (p : Ω → ℝ) (k : ℕ) (X : Ω → β) (y : β) :
    mass (fun a : Samples p k => X a.1) y =
      ∑ x, if X x = y then (copies p k x : ℝ) / Fintype.card (Samples p k) else 0 := by
  rw [mass, sample_count, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : X x = y <;> simp [hx]

theorem tendsto_mass (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : Ω → β) (y : β) :
    Tendsto (fun k => mass (fun a : Samples p k => X a.1) y) atTop (𝓝 (push p X y)) := by
  simp only [sample_mass, push]
  apply tendsto_finsetSum
  intro x _
  by_cases hx : X x = y
  · simp only [hx, ite_true]
    exact tendsto_proportion p h hs x
  · simp only [hx, ite_false]
    exact tendsto_const_nhds

/-- A single sequence of uniform sources approximates the entropy of every
finite-valued reading of an arbitrary finite probability space. -/
theorem tendsto_entropy [Fintype β] (p : Ω → ℝ) (h : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (X : Ω → β) :
    Tendsto (fun k => entropy (fun a : Samples p k => X a.1)) atTop (𝓝 (entropyWith p X)) := by
  unfold entropy entropyWith shannon
  apply Filter.Tendsto.neg
  apply tendsto_finsetSum
  intro y _
  have ht := Real.continuous_mul_log.continuousAt.tendsto.comp (tendsto_mass p h hs X y)
  simpa only [Function.comp_def, Real.logb, ← mul_div_assoc] using ht.div_const (Real.log 2)

end QGCT.Entropy.Types
