module

public import QGCT.Cuts.Product

/-!
# Simultaneous lower estimates from disjoint sampled events
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

namespace Law

variable {α β : Type*} [Fintype α] (μ : Law α)

theorem separate (J : Finset β) (P : β → α → Prop)
    {f : α → ℝ} {v : β → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hd : ∀ i ∈ J, ∀ j ∈ J, ∀ a, P i a → P j a → i = j)
    (he : ∀ i ∈ J, ∀ a, P i a → v i ≤ f a) :
    ∑ i ∈ J, v i * μ.prob (P i) ≤ μ.mean f := by
  unfold prob
  simp only [← scale]
  rw [← μ.sum J (fun i a => v i * if P i a then (1:ℝ) else 0)]
  apply μ.mono
  intro a
  by_cases hx : ∃ i ∈ J, P i a
  · obtain ⟨i,hi,hp⟩ := hx
    rw [sum_eq_single_of_mem i hi,ite_eq_left hp,mul_one]
    · exact he _ hi _ hp
    intro j hj hn
    rw [ite_eq_right (show ¬ P j a from fun h => hn (hd j hj i hi a h hp)),mul_zero]
  push Not at hx
  rw [sum_eq_zero (fun i hi => by rw [ite_eq_right (hx i hi),mul_zero])]
  exact hf a

theorem separate_scale (J : Finset β) (P : β → α → Prop)
    {f : α → ℝ} {v : β → ℝ} {c : ℝ} (hf : ∀ a, 0 ≤ f a)
    (hd : ∀ i ∈ J, ∀ j ∈ J, ∀ a, P i a → P j a → i = j)
    (he : ∀ i ∈ J, ∀ a, P i a → v i ≤ f a)
    (hv : ∀ i ∈ J, 0 ≤ v i) (hc : 0 ≤ c) (hp : ∀ i ∈ J, 1 ≤ c * μ.prob (P i)) :
    ∑ i ∈ J, v i ≤ c * μ.mean f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (μ.separate J P hf hd he) hc)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    simpa only [one_mul,mul_assoc,mul_comm (μ.prob (P i))]
      using mul_le_mul_of_nonneg_right (hp i hi) (hv i hi)

theorem uniform_rename (e : α ≃ α) [Nonempty α] (P : α → Prop) :
    (uniform α).prob (fun a => P (e a)) = (uniform α).prob P :=
  Equiv.sum_comp e (fun a => (Fintype.card α : ℝ)⁻¹ * if P a then (1:ℝ) else 0)

theorem pigeon [Fintype β] (key : α → β) (P : α → Prop)
    (h : ∀ a, μ.prob (fun b => key b = key a) ≤ μ.prob P) :
    1 ≤ (Fintype.card β:ℝ) * μ.prob P := by
  have hu := μ.union univ (fun c a => key a = c)
  simp only [mem_univ,true_and,exists_eq',true_prob] at hu
  calc
    _ ≤ _ := hu
    _ ≤ ∑ _c : β, μ.prob P := by
      apply sum_le_sum
      intro c _
      by_cases hc : ∃ a, key a = c
      · obtain ⟨a,rfl⟩ := hc
        exact h a
      push Not at hc
      simpa [prob,hc] using μ.pr_nonneg P
    _ = _ := by simp

end Law

end QGCT.Cuts
