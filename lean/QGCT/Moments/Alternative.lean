module

public import QGCT.Moments.Game

/-!
# Two short lists for a bounded payoff matrix

Either a short list of columns achieves positive total at every row,
or a short list of rows caps every column at less than the specified
margin on average. We need no effectivity assumption on the matrix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset

namespace QGCT.Moments.Game

variable {I J : Type*} [Fintype I] [Fintype J]

theorem dual [Nonempty I] {A : I → J → ℝ} {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {a : ℝ} (h : ∀ j, ∑ i, w i * A i j ≤ a * ∑ i, w i) :
    Responds (fun j i => A i j) a := by
  intro v hv
  by_contra! h'
  have h₁ : (∑ i, w i)*(a*∑ j, v j) < ∑ i, w i * ∑ j, v j*A i j := by
    rw [sum_mul]
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (h' i) (hw i)
  have h₂ : (∑ i, w i * ∑ j, v j*A i j) ≤ (∑ j, v j)*(a*∑ i, w i) := by
    calc
      _ = ∑ j, v j * ∑ i, w i * A i j := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hv j).le
  linarith only [h₁,h₂]

theorem alternative [Nonempty I] {A : I → J → ℝ} (hA : ∀ i j, |A i j| ≤ 1)
    {B n q : ℕ} (hB : 0 < B) (hI : Fintype.card I ≤ 2^n) (hJ : Fintype.card J ≤ 2^q) :
    (∃ v : Fin (samples B n) → J, ∀ i, 0 < ∑ t, A i (v t)) ∨
    (∃ z : Fin (samples B q) → I, ∀ j, (B:ℝ) * ∑ t, A (z t) j < samples B q) := by
  by_cases h : ∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∃ j, 2*rate B*(∑ i,w i) ≤ ∑ i, w i*A i j
  · left
    have hf : Responds (fun i j => -A i j) (-(2*rate B)) := by
      intro w hw
      obtain ⟨j,hj⟩ := h w hw
      refine ⟨j,?_⟩
      simp only [mul_neg,sum_neg_distrib,neg_mul]
      exact neg_le_neg hj
    obtain ⟨v,hv⟩ := uniform (A := fun i j => -A i j)
      (fun i j => by simpa using hA i j) (rate_pos hB) (rate_le hB) hf hI (rate_samples hB n)
    refine ⟨v,fun i => ?_⟩
    simpa [sum_neg_distrib] using hv i
  · right
    push Not at h
    obtain ⟨w,hw,h⟩ := h
    have hf := dual (A := A) hw (fun j => (h j).le)
    obtain ⟨z,hz⟩ := uniform (A := fun j i => A i j)
      (fun j i => hA i j) (rate_pos hB) (rate_le hB) hf hJ (rate_samples hB q)
    refine ⟨z,fun j => ?_⟩
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (hz j) (by positivity : (0:ℝ) < B))
    unfold rate
    field_simp
    ring

end QGCT.Moments.Game
