module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite exchanges with exact costs

A configuration is a multiset of states. An execution consumes the
required input of one rule, produces its output, and keeps every other
state untouched. The execution is sequential. Running two executions on
disjoint portions of a multiset is a derived operation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical

variable {α : Type*}

structure Move (α : Type*) where
  take : Multiset α
  give : Multiset α
  cost : ℕ

abbrev Rules (α : Type*) := Finset (Move α)

/-- A sequence of paid or free exchanges, with total expenditure recorded. -/
inductive Run (R : Rules α) : Multiset α → Multiset α → ℕ → Prop where
  | refl (A) : Run R A A 0
  | cons (m : Move α) (hm : m ∈ R) (Z : Multiset α)
      {B : Multiset α} {c : ℕ} (rest : Run R (m.give + Z) B c) :
      Run R (m.take + Z) B (m.cost + c)

def load (p : α → ℚ) (A : Multiset α) := (A.map p).sum

@[simp] theorem load_zero (p : α → ℚ) : load p 0 = 0 := by simp [load]

@[simp] theorem load_single (p : α → ℚ) (a : α) : load p {a} = p a := by simp [load]

@[simp] theorem load_add (p : α → ℚ) (A B : Multiset α) :
    load p (A + B) = load p A + load p B := by simp [load]

@[simp] theorem load_smul (p : α → ℚ) (n : ℕ) (A : Multiset α) :
    load p (n • A) = n * load p A := by simp [load, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

/-- Rational prices may be signed. The quantity of interest is the
difference between target and source prices. -/
def Feasible (R : Rules α) (p : α → ℚ) : Prop :=
  ∀ m ∈ R, load p m.give ≤ load p m.take + m.cost

def Conservative (R : Rules α) : Prop := ∀ m ∈ R, m.give.card = m.take.card

namespace Run

variable {R : Rules α} {A B C D : Multiset α} {c d : ℕ}

theorem single (m : Move α) (hm : m ∈ R) : Run R m.take m.give m.cost := by
  simpa only [add_zero] using Run.cons m hm 0 (.refl _)

theorem trans (h : Run R A B c) (k : Run R B C d) : Run R A C (c + d) := by
  induction h with
  | refl => simpa only [zero_add] using k
  | cons m hm Z _ ih =>
    rw [Nat.add_assoc]
    exact .cons m hm Z (ih k)

theorem right (h : Run R A B c) (D : Multiset α) : Run R (A + D) (B + D) c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    rw [add_assoc]
    exact .cons m hm (Z + D) (by rw [← add_assoc]; exact ih)

theorem left (h : Run R A B c) (D : Multiset α) : Run R (D + A) (D + B) c := by
  simpa only [add_comm D] using h.right D

theorem add (h : Run R A B c) (k : Run R C D d) : Run R (A + C) (B + D) (c + d) :=
  (h.right C).trans (k.left B)

theorem smul (h : Run R A B c) (n : ℕ) : Run R (n • A) (n • B) (n * c) := by
  induction n with
  | zero => simp only [zero_nsmul, zero_mul]; exact .refl _
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, Nat.succ_mul]
    exact ih.add h

theorem card (h : Run R A B c) (hc : Conservative R) : B.card = A.card := by
  induction h with
  | refl => rfl
  | cons m hm Z _ ih => rw [ih, Multiset.card_add, Multiset.card_add, hc m hm]

theorem sound (h : Run R A B c) {p : α → ℚ} (hp : Feasible R p) :
    load p B ≤ load p A + c := by
  induction h with
  | refl => simp
  | cons m hm Z _ ih =>
    rw [load_add] at ih
    rw [load_add, Nat.cast_add]
    linarith [hp m hm]

/-- The reserve cancels from the price inequality. -/
theorem reserve_bound {s t : α} {Z : Multiset α} {k : ℕ}
    (h : Run R (Z + k • {s}) (Z + k • {t}) c) {p : α → ℚ} (hp : Feasible R p) :
    (k : ℚ) * (p t - p s) ≤ c := by
  have hu := h.sound hp
  simp only [load_add, load_smul, load_single] at hu
  linarith

end Run

end QGCT.Batch
