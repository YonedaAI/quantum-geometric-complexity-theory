module

public import QGCT.Masking.QueryVectorColumn

/-!
# Relative binary distance, joint row errors, puncturing and masking
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {r : ℕ}

section Distance

variable {R I J L : Type*} [Field R] [Fintype I] [Fintype J] [Fintype L]
    {M M' : Matrix I J R} {N N' : Matrix I L R}

/-- Every nontrivial linear combination of the first block has distance
strictly greater than `r` to the span of the second block. -/
def DistanceMod (r : ℕ) (M : Matrix I J R) (N : Matrix I L R) :=
  ∀ u, u ≠ 0 → ∀ v, r < #{x | M.mulVec u x ≠ N.mulVec v x}

theorem DistanceMod.independent (h : DistanceMod r M N) : IndependentMod M N := by
  intro u v e
  by_contra hu
  simpa [e] using h u hu v

/-- Arbitrary joint row corruption, with the union of the two supports charged. -/
theorem DistanceMod.corrupt (h : DistanceMod r M N)
    (he : #{x | M x ≠ M' x ∨ N x ≠ N' x} ≤ r) :
    IndependentMod M' N' := by
  intro u v e
  by_contra hu
  refine (h u hu v).not_ge (le_trans (card_le_card ?_) he)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! ht
  apply (mem_filter.mp hx).2
  rw [Matrix.mulVec, Matrix.mulVec]
  simp only [ht.1, ht.2]
  exact congrFun e x

/-- Arbitrary puncturing of rows. The cost is the number of missing rows.
Extra repetitions in the new row index carry no penalty. -/
theorem DistanceMod.reindex {I' : Type*} (h : DistanceMod r M N) (f : I' → I)
    (he : #{x | x ∉ Set.range f} ≤ r) :
    IndependentMod (M.submatrix f id) (N.submatrix f id) := by
  intro u v e
  by_contra hu
  refine (h u hu v).not_ge (le_trans (card_le_card ?_) he)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨y,rfl⟩
  exact (mem_filter.mp hx).2 (congrFun e y)

theorem DistanceMod.correct (h : DistanceMod r M N) (D : Matrix L J R) :
    DistanceMod r (M + N*D) N := by
  intro u hu v
  have he := h u hu (v - D.mulVec u)
  simpa only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_sub,Pi.sub_apply,
    Pi.add_apply,ne_eq,eq_sub_iff_add_eq] using he

end Distance

/-- The shared cost and the rank of the easy block control every
linear combination, including those that use redundant outputs. -/
theorem distance_of_hard {F : BitString n → BitString j}
    {G : BitString n → BitString m} (q : Mode)
    (hF : ∀ π : BooleanFunction j, Component π → HardBall (π ∘ F) k k r)
    (hG : q.cost (coordinates G) + 6*((binary G).rank+1) ≤ k) :
    DistanceMod r (binary F) (binary G) := by
  intro u hu v
  have he : Noise.edits (project u ∘ F) (project v ∘ G) > r := by
    by_contra! h
    have hh := hF _ (project_component hu) (origin n) false (project v ∘ G)
    rw [show Variant (project u ∘ F) (origin n) false = project u ∘ F by
      funext x;simp [Variant]] at hh
    exact (hh h).2.not_ge ((column_cheap q G v).trans (Nat.cast_le.mpr hG))
  simpa only [Noise.edits,binary_apply, ne_eq,Equiv.apply_eq_iff_eq] using he

theorem distance_of_pool {F : BitString n → BitString j}
    {G : BitString n → BitString m} (q : Mode)
    (hF : ∀ π : BooleanFunction j, Component π → HardBall (π ∘ F) k k r)
    (hG : 7*q.cost (coordinates G)+6*(n+1) ≤ k) :
    DistanceMod r (binary F) (binary G) := by
  have hh := (binary_rank G).trans (q.count _)
  exact distance_of_hard q hF (by omega)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
