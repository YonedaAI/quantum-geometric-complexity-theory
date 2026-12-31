module

public import QGCT.Intersection.Layer

/-!
# Real equicorrelated vectors indexed by arbitrary events
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

variable [Fintype X]

abbrev Space (X : Type*) := EuclideanSpace ℝ (Option (Set X))

def vector (A : Set X) : Space X :=
  EuclideanSpace.single none (Real.sqrt sharp) +
  EuclideanSpace.single (some A) (Real.sqrt (1-sharp))

theorem same (A : Set X) : inner ℝ (vector A) (vector A) = 1 := by
  have hp := sharp_pos.le
  have hq := sub_nonneg.mpr sharp_lt.le
  unfold vector
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single]
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem diff {A B : Set X} (hab : A ≠ B) : inner ℝ (vector A) (vector B) = sharp := by
  have hp := sharp_pos.le
  simp [vector, inner_add_left, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, Real.sq_sqrt hp, Ne.symm hab]

def standard (X : Type*) [Fintype X] : Family X (Space X) where
  dir := vector
  unit A := by
    have h := same A
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (vector A)]
  overlap := diff
end QGCT.Intersection
