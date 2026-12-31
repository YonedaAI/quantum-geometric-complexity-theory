module

public import QGCT.Cuts.Law

/-!
# Cylinder probabilities for finite independent samples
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

variable {α β : Type*} [Fintype α] [Fintype β] (μ : Law α)

theorem union {ι : Type*} (s : Finset ι) (P : ι → α → Prop) :
    μ.prob (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, μ.prob (P i) := by
  simp only [prob]
  rw [← μ.sum s (fun i a => if P i a then (1:ℝ) else 0)]
  apply μ.mono
  intro a
  split
  · rename_i h
    obtain ⟨i,hi,hp⟩ := h
    simpa only [ite_eq_left hp] using single_le_sum
      (f := fun j => if P j a then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hi
  exact sum_nonneg fun _ _ => by split <;> norm_num

def uniform (α : Type*) [Fintype α] [Nonempty α] : Law α where
  wt _ := (Fintype.card α : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

variable [DecidableEq β]

def independent (ν : β → Law α) : Law (β → α) where
  wt f := ∏ i, (ν i).wt (f i)
  pos f := prod_nonneg fun _ _ => Law.pos _ _
  total := by
    rw [← Fintype.prod_sum (fun i a => (ν i).wt a)]
    simp only [total,prod_const_one]

theorem expect_prod (ν : β → Law α) (f : β → α → ℝ) :
    (independent ν).mean (fun a => ∏ i, f i (a i)) =
      ∏ i, (ν i).mean (f i) := by
  simp only [mean,independent,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (ν i).wt a * f i a)).symm

theorem all (ν : β → Law α) (P : β → α → Prop) :
    (independent ν).prob (fun a => ∀ i, P i (a i)) =
      ∏ i, (ν i).prob (P i) := by
  simp only [prob]
  rw [← expect_prod ν (fun i a => if P i a then (1:ℝ) else 0)]
  apply congrArg (independent ν).mean
  funext a
  split
  · rename_i h
    exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
  rename_i h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem true_prob : μ.prob (fun _ => True) = 1 := by simp [prob]

theorem on_set (ν : β → Law α) (R : Finset β) (P : β → α → Prop) :
    (independent ν).prob (fun a => ∀ i ∈ R, P i (a i)) =
      ∏ i ∈ R, (ν i).prob (P i) := by
  rw [all ν (fun i a => i ∈ R → P i a)]
  refine (prod_subset (subset_univ R) ?_).symm.trans ?_
  · intro i _ hi
    simp [hi,true_prob]
  exact prod_congr rfl fun i hi => pr_congr _ (fun _ => by simp [hi])

theorem atom (x : α) : μ.prob (fun a => a = x) = μ.wt x := by
  simp [prob,mean]

theorem cylinder (ν : β → Law α) (R : Finset β) (f : β → α) :
    (independent ν).prob (fun a => ∀ i ∈ R, a i = f i) =
      ∏ i ∈ R, (ν i).wt (f i) := by
  rw [on_set ν R (fun i a => a = f i)]
  exact prod_congr rfl fun i _ => atom _ _

end Law

end QGCT.Cuts
