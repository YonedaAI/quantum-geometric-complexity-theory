module

public import QGCT.Cuts.Dichotomy

/-!
# Finite laws for joint experiments and nonnegative gate increments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

structure Law (α : Type*) [Fintype α] where
  wt : α → ℝ
  pos : ∀ a, 0 ≤ wt a
  total : ∑ a, wt a = 1

namespace Law

variable {α β : Type*} [Fintype α] [Fintype β] (μ : Law α)

def mean (f : α → ℝ) : ℝ := ∑ a, μ.wt a * f a

def prob (P : α → Prop) : ℝ := μ.mean fun a => if P a then 1 else 0

theorem nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.mean f :=
  sum_nonneg fun a _ => mul_nonneg (μ.pos a) (h a)

theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.pos a)

@[simp] theorem const (c : ℝ) : μ.mean (fun _ => c) = c := by
  rw [mean,← sum_mul,μ.total,one_mul]

theorem le_const {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : μ.mean f ≤ c :=
  (μ.mono (g := fun _ => c) h).trans (μ.const c).le

theorem add (f g : α → ℝ) : μ.mean (fun a => f a + g a) = μ.mean f + μ.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (f g : α → ℝ) : μ.mean (fun a => f a - g a) = μ.mean f - μ.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem scale (c : ℝ) (f : α → ℝ) : μ.mean (fun a => c * f a) = c * μ.mean f := by
  simp only [mean,mul_sum,mul_left_comm c]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    μ.mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.mean (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem comm (ν : Law β) (f : α → β → ℝ) :
    μ.mean (fun a => ν.mean (f a)) = ν.mean (fun b => μ.mean (fun a => f a b)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem pr_nonneg (P : α → Prop) : 0 ≤ μ.prob P :=
  μ.nonneg (by intro a; split <;> norm_num)

theorem pr_congr {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) : μ.prob P = μ.prob Q := by
  rw [show P = Q from funext fun a => propext (h a)]

theorem pr_le {P Q : α → Prop} (h : ∀ a, P a → Q a) : μ.prob P ≤ μ.prob Q := by
  apply μ.mono
  intro a
  by_cases hp : P a
  · simp [hp,h a hp]
  simp [hp]; split <;> norm_num

theorem pr_not (P : α → Prop) : μ.prob (fun a => ¬ P a) = 1 - μ.prob P := by
  unfold prob
  rw [← μ.const 1,← μ.sub]
  apply congrArg μ.mean
  funext a
  by_cases h : P a <;> simp [h]

theorem lower {P : α → Prop} {f : α → ℝ} {c : ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : ∀ a, P a → c ≤ f a) :
    c * μ.prob P ≤ μ.mean f := by
  rw [prob,← μ.scale]
  apply μ.mono
  intro a
  split
  · rw [mul_one]; exact h a (by assumption)
  simpa using hf a

end Law

end QGCT.Cuts
