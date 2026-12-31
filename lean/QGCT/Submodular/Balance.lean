module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A finite balance lemma

A source with a small uniform component and a damped positive update
give simultaneous one-sided inequalities at every state. A finite
descent in total variation suffices. No topological fixed-point
principle, infinite series or convergence assumption is used.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {P I : Type*} [Fintype P]

def dev (a b : P → ℝ) := ∑ i, |a i - b i|

lemma dev_nonneg (a b : P → ℝ) : 0 ≤ dev a b := sum_nonneg fun _ _ => abs_nonneg _

lemma dev_at (a b : P → ℝ) (i : P) : |a i - b i| ≤ dev a b :=
  single_le_sum (f := fun j => |a j - b j|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma dev_zero {a : P → ℝ} (ha : 0 ≤ a) : dev a 0 = ∑ i, a i := by
  apply sum_congr rfl
  intro i _
  rw [Pi.zero_apply, sub_zero, abs_of_nonneg (ha i)]

lemma dev_sum (s : Finset I) (a b : I → P → ℝ) :
    dev (fun i => ∑ j ∈ s, a j i) (fun i => ∑ j ∈ s, b j i) ≤
      ∑ j ∈ s, dev (a j) (b j) := by
  unfold dev
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma dev_add (a b c d : P → ℝ) : dev (a+c) (b+d) ≤ dev a b + dev c d := by
  unfold dev
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact abs_add_le _ _

def point (j : P) (a : ℝ) (i : P) := if i = j then a else 0

omit [Fintype P] in
lemma point_nonneg (j : P) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ point j a := by
  intro i
  unfold point
  split
  · exact ha
  · exact le_rfl

omit [Fintype P] in
@[simp] lemma point_self (j : P) (a : ℝ) : point j a j = a := by simp [point]

@[simp] lemma dev_point (j : P) (a b : ℝ) : dev (point j a) (point j b) = |a-b| := by
  have he (i : P) : |point j a i - point j b i| = if i = j then |a - b| else 0 := by
    by_cases h : i = j <;> simp [point, h]
  simp [dev, he]

variable (T : (P → ℝ) → P → ℝ) (k : ℝ)

structure Update : Prop where
  positive : 0 < k
  nonneg : ∀ a, 0 ≤ a → 0 ≤ T a
  zero : T 0 = 0
  bound : ∀ a b, 0 ≤ a → 0 ≤ b → dev (T a) (T b) ≤ k * dev a b

lemma approximate (F : (P → ℝ) → P → ℝ) (hp : ∀ a, 0 ≤ a → 0 ≤ F a)
    (hc : ∀ a b, 0 ≤ a → 0 ≤ b → 2 * dev (F a) (F b) ≤ dev a b)
    {e : ℝ} (he : 0 < e) : ∃ a, 0 ≤ a ∧ dev (F a) a ≤ e := by
  by_contra! h
  have descent (m : ℕ) : ∃ a, 0 ≤ a ∧ dev (F a) a + m * e / 2 ≤ dev (F 0) 0 := by
    induction m with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha, hm⟩ := ih
      refine ⟨F a, hp _ ha, ?_⟩
      push_cast
      linarith only [hm, h a ha, hc _ _ (hp _ ha) ha]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * dev (F 0) 0 / e)
  obtain ⟨a, _, h'⟩ := descent m
  linarith only [h', dev_nonneg (F a) a, (div_lt_iff₀ he).mp hm]

variable {T k}

/-- A probability-mass bound for a one-sided balance inequality.
The distinguished state receives mass one even on a huge state space. -/
theorem Update.balance (h : Update T k) (root : P) {e : ℝ}
    (he : 0 < e) (hcard : Fintype.card P * e = 1) :
    ∃ a : P → ℝ, 0 ≤ a ∧ (∑ i, a i) ≤ 8 ∧ 1 ≤ a root ∧
      ∀ i, e + T a i / (2*k) ≤ a i := by
  let F (a : P → ℝ) (i : P) := point root 1 i + 2*e + T a i / (2*k)
  have hk := h.positive
  have hk' : 0 < 2*k := by linarith
  have hp (a) (ha : 0 ≤ a) : 0 ≤ F a := by
    intro i
    exact add_nonneg (add_nonneg (point_nonneg root zero_le_one i)
      (by linarith)) (div_nonneg (h.nonneg a ha i) hk'.le)
  have hc (a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * dev (F a) (F b) ≤ dev a b := by
    have heq : dev (F a) (F b) = dev (T a) (T b) / (2*k) := by
      unfold dev
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      unfold F
      rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hk']
    rw [heq, ← mul_div_assoc, div_le_iff₀ hk']
    linarith only [h.bound _ _ ha hb]
  obtain ⟨a, ha, hd⟩ := approximate F hp hc he
  have both (i) := abs_le.mp ((dev_at _ _ i).trans hd)
  have lo (i) : point root 1 i + e + T a i / (2*k) ≤ a i := by
    have hu := (both i).2
    unfold F at hu
    linarith
  refine ⟨a, ha, ?_, ?_, fun i => le_trans ?_ (lo i)⟩
  · have hu (i) : a i ≤ point root 1 i + 3*e + T a i / (2*k) := by
      have hl := (both i).1
      unfold F at hl
      linarith
    have hv := sum_le_sum (s := univ) (fun i _ => hu i)
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, card_univ] at hv
    have hp' : ∑ i, point root 1 i = 1 := by simp [point]
    have hT := h.bound a 0 ha le_rfl
    rw [h.zero, dev_zero (h.nonneg a ha), dev_zero ha] at hT
    have hl : (∑ i, T a i) / (2*k) ≤ (∑ i, a i) / 2 := by
      rw [div_le_iff₀ hk']
      linarith only [hT]
    linarith only [hv, hcard, hp', hl]
  · have hl := lo root
    rw [point_self] at hl
    linarith only [hl, he, div_nonneg (h.nonneg _ ha root) hk'.le]
  · linarith only [show 0 ≤ point root 1 i from point_nonneg _ zero_le_one i]

end QGCT.Balance
