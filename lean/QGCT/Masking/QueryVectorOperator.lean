module

public import QGCT.Masking.QueryVectorFamilies

/-!
# From relative Hamming distance to operator rank distance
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

variable {K I J L W : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype W]
    {r : ℕ} {A : Matrix I J K} {B : Matrix I L K} {e : I → W}
    {P : J → Matrix W W K} {Q : L → Matrix W W K}

def Encodes (e : I → W) (P : J → Matrix W W K) (A : Matrix I J K) :=
  ∀ x y i, P i (e x) (e y) = if x=y then A x i else 0

def combination (P : J → Matrix W W K) (u : J → K) := ∑ i, u i • P i

variable [DecidableEq I]

omit [Fintype I] [Fintype J] [Fintype W] [DecidableEq I] in
theorem Encodes.sub {R : J → Matrix W W K} {C : Matrix I J K}
    (h : Encodes e P A) (g : Encodes e R C) :
    Encodes e (fun i => P i - R i) (A-C) := by
  intro x y i
  simp only [Matrix.sub_apply,h _ _ _,g _ _ _]
  split <;> simp

omit [Fintype I] [Fintype J] [Fintype L] [Fintype W] [DecidableEq I] in
theorem Encodes.join (h : Encodes e P A) (g : Encodes e Q B) :
    Encodes e (Sum.elim P Q) (A.fromCols B) := by
  intro x y i
  cases i with
  | inl i => exact h _ _ _
  | inr i => exact g _ _ _

omit [Fintype I] [Fintype W] in
theorem Encodes.block (h : Encodes e P A) (u : J → K) :
    (combination P u).submatrix e e = Matrix.diagonal (A.mulVec u) := by
  ext x y
  by_cases he : x=y
  · subst y
    simp [combination,h _ _ _,Matrix.mulVec,dotProduct,mul_comm]
  simp [combination,h _ _ _,he]

def OperatorDistance (r : ℕ) (P : J → Matrix W W K) (Q : L → Matrix W W K) :=
  ∀ u, u ≠ 0 → ∀ v, r < (combination P u - combination Q v).rank

omit [DecidableEq I] in
theorem DistanceMod.operator (h : DistanceMod r A B) (hp : Encodes e P A) (hq : Encodes e Q B) :
    OperatorDistance r P Q := by
  intro u hu v
  apply lt_of_lt_of_le _ (Matrix.rank_submatrix_le_of_finite_width _ e e)
  rw [Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,hp.block,hq.block,Matrix.diagonal_sub,Matrix.rank_diagonal,
    Fintype.card_subtype]
  simpa only [ne_eq,sub_eq_zero] using h u hu v

omit [Fintype W] in
theorem OperatorDistance.obstruct (h : OperatorDistance r P Q) {u : J → K} {v : L → K}
    {E : Matrix W W K} (he : E.rank ≤ r) (hx : combination P u = combination Q v + E) :
    u = 0 := by
  by_contra hu
  exact (h _ hu v).not_ge (by rw [hx,add_sub_cancel_left];exact he)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
