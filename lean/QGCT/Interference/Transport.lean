module

public import QGCT.Interference.Average

/-!
# Time-ordered transfer and the support of a positive evolution
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} (S : Set α)

variable {R : Type*} [Semiring R]
section
variable {Y : Type*} [Fintype Y] [DecidableEq Y] (A : Stage α X → Matrix Y Y R)

/-- Column states evolve by left multiplication, in the order of the list. -/
def transport (D : Network α X) := (D.map A).foldr (fun B C => C * B) 1

@[simp] theorem transport_nil : transport A [] = 1 := rfl

@[simp] theorem transport_cons (g : Stage α X) (D : Network α X) :
    transport A (g::D) = transport A D * A g := rfl

theorem transport_append (D E : Network α X) :
    transport A (D ++ E) = transport A E * transport A D := by
  induction D with
  | nil => simp
  | cons g D ih => rw [List.cons_append,transport_cons,ih,transport_cons,Matrix.mul_assoc]

theorem last (D : Network α X) (g : Stage α X) :
    transport A (D ++ [g]) = A g * transport A D := by
  simp [transport_append]

end

variable [Fintype X] [DecidableEq X] (A : Stage α X → Matrix X X R)

theorem localized (ha : ∀ g y x, A g y x ≠ 0 → g.tag S x = g.tag S y)
    (D : Network α X) (s t : X) (h : transport A D t s ≠ 0) :
    t ∈ reach S D {s} := by
  induction D using List.reverseRecOn generalizing t with
  | nil =>
    by_contra hn
    exact h (by simp_all)
  | append_singleton D g ih =>
    rw [last, Matrix.mul_apply] at h
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [reach_append]
    exact ⟨x,ih x (right_ne_zero_of_mul hx),ha g t x (left_ne_zero_of_mul hx)⟩

variable (B : Stage α X → Matrix X X ℚ)
theorem transport_nonneg (ha : ∀ g y x, 0 ≤ B g y x)
    (D : Network α X) (s t : X) : 0 ≤ transport B D t s := by
  induction D generalizing s with
  | nil => simp [Matrix.one_apply];split <;> norm_num
  | cons g D ih =>
    rw [transport_cons,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (ih j) (ha _ _ _))

theorem transport_positive (ha : ∀ g y x, 0 ≤ B g y x)
    (hb : ∀ g y x, g.tag S x = g.tag S y → 0 < B g y x)
    (D : Network α X) (s t : X) (h : t ∈ reach S D {s}) :
    0 < transport B D t s := by
  induction D using List.reverseRecOn generalizing t with
  | nil =>
    have he : t = s := h
    simp [he]
  | append_singleton D g ih =>
    rw [reach_append] at h
    obtain ⟨x,hx,he⟩ := h
    rw [last,Matrix.mul_apply]
    exact sum_pos' (fun j _ => mul_nonneg (ha _ _ _) (transport_nonneg B ha D s j))
      ⟨x,mem_univ _,mul_pos (hb _ _ _ he) (ih x hx)⟩

theorem projected (D : Network α X) (s t : X) :
    transport (mean S) D t s ≠ 0 ↔ t ∈ reach S D {s} := by
  refine ⟨localized S _ (fun g y x hx => (linked S g y x).mp
    (lt_of_le_of_ne (nonneg S g y x) (Ne.symm hx))) D s t,?_⟩
  exact fun h => (transport_positive S _ (nonneg S) (fun g y x =>
      (linked S g y x).mpr) D s t h).ne'
end QGCT.Interference
