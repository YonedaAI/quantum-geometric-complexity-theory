module

public import QGCT.Frames.Binary
public import QGCT.Frames.Optimum

/-!
# Lifting balanced planar directions over orthogonal Walsh modes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

theorem bottom_inner (j k : BitString (d+d)) (w z : Bool → ℝ) :
    (∑ y, bottom j w y * bottom k z y) =
      (2 * ∑ b, w b * z b) * (if j = k then (2:ℝ)^(d+d) else 0) := by
  rw [binary_sum, mul_sum, sum_mul, ← right_orthogonal]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [bottom, extend, Fin.cons_zero, Fin.tail_cons]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt 2) (w b), Real.mul_self_sqrt (by norm_num)]

variable {μ : Type}

/-- Distinct modes are automatically orthogonal. At one mode
the assigned real directions must be orthonormal. -/
structure Directions (ι μ : Type) [Fintype ι] where
  slot : ι → μ
  vec : ι → Bool → ℝ
  isometry : ∀ i j, slot i = slot j →
    (∑ b, vec i b * vec j b) = if i = j then 1 else 0
  primal : ∀ b, (∑ i, 2 * (vec i b)^2) = (Fintype.card ι:ℝ)
  dual : ∀ b, (∑ i, (rotate (vec i) b)^2) = (Fintype.card ι:ℝ)

def Directions.lift (W : Directions ι μ) (j : μ ↪ BitString (d+d)) :
    Flat (d+d+1) ι where
  u i := top (j (W.slot i)) (W.vec i)
  v i := bottom (j (W.slot i)) (W.vec i)
  first x := by
    simp only [top, mul_pow, row_unit, mul_one]
    exact W.dual _
  second y := by
    simp only [bottom, mul_pow, col_unit, mul_one, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact W.primal _
  dot i k := by
    simp only [bottom_inner, j.injective.eq_iff]
    by_cases h : W.slot i = W.slot k
    · rw [W.isometry i k h, ite_eq_left h, pow_succ]
      split <;> ring
    have hn : i ≠ k := fun e => h (congrArg W.slot e)
    rw [ite_eq_right h, ite_eq_right hn, mul_zero]
  change i := intertwine _ _

theorem Directions.exists_lift [Fintype μ] (W : Directions ι μ)
    (hm : Fintype.card μ ≤ 2^(d+d)) (hc : Fintype.card ι = r) :
    Balanced (d+d+1) r := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card μ ≤ Fintype.card (BitString (d+d)) by
      simpa [BitString, Fintype.card_fun] using hm)
  exact ⟨ι, inferInstance, hc, ⟨W.lift j⟩⟩
end QGCT.Frames
