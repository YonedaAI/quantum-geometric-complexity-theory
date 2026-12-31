module

public import QGCT.Masking.QueryVectorGLDense

/-!
# Exponential size obstruction for transport through a menu of cheap address maps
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {r : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

variable {t : ℕ} {T : Fin (m+1) → Payload j}

open Matrix

variable [Fintype I] [DecidableEq I] {K : Type*} [Field K] {a b : Fin (m+1)}

/-- Arbitrary changes within the two sets of label classes, with a middle
matrix supported on a union of low-cost permutation graphs. The choice of
individual coefficients and exceptions to graph occupancy is unrestricted. -/
def Assembled (F G : BitString n → BitString j) (k l : ℕ) (D : Matrix R R K) :=
  ∃ (Y W Z : Matrix R R K) (e : Fin l → Equiv.Perm R),
    LabelSupport (labels G) (labels G) Y ∧ LabelSupport (labels F) (labels F) Z ∧
    Covered e W ∧ (∀ i, ∃ (N : ℕ) (A B : I × Fin n ≃ Fin N) (q : Mode),
      q.cost (coordinates (packedPermutation A B (e i))) ≤ k) ∧ D=Y*W*Z

theorem Family.assembly (hT : Family E t k r T) (he : a≠b)
    (hj : 0<j) (hk : 6*(j+1)≤k)
    {U : GL R K} (hu : LabelSupport (labels (E.write (T a))) (labels (E.write (T b))) U.val)
    {D : Matrix R R K} (hd : Assembled (E.write (T a)) (E.write (T b)) k l D) :
    (1 - l * Real.sqrt (remainder n (r+1)^(Fintype.card I-k))) * (Fintype.card R:ℝ) ≤
      (l+1:ℝ)*(U.val-D).rank := by
  obtain ⟨Y,W,Z,e,hY,hZ,hw,hc,rfl⟩ := hd
  have hh (i : Fin l) :
      frequency (fun z => labels (E.write (T a)) z = labels (E.write (T b)) (e i z)) ^ 2 ≤
        remainder n (r+1) ^ (Fintype.card I-k) := by
    obtain ⟨N,A,B,q,hq⟩ := hc i
    exact hT.frequency_bound he hj hk (e i) A B q hq
  simpa only [Fintype.card_fin] using hu.dense_cover_bound hw hY hZ hh

theorem Family.assembly_size (hT : Family E t k r T) (he : a≠b)
    (hj : 0<j) (hk : 6*(j+1)≤k)
    {U : GL R K} (hu : LabelSupport (labels (E.write (T a))) (labels (E.write (T b))) U.val)
    (hd : Assembled (E.write (T a)) (E.write (T b)) k l U.val) :
    1 ≤ (l:ℝ)^2 * remainder n (r+1)^(Fintype.card I-k) := by
  have hh := hT.assembly he hj hk hu hd
  rw [sub_self,Matrix.rank_zero,Nat.cast_zero,mul_zero] at hh
  have hp : 0<(Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : 1 ≤ l * Real.sqrt (remainder n (r+1)^(Fintype.card I-k)) := by
    by_contra! h
    exact (mul_pos (sub_pos.mpr h) hp).not_ge hh
  have hz := pow_le_pow_left₀ zero_le_one hl 2
  rwa [one_pow,mul_pow,Real.sq_sqrt (pow_nonneg (remainder_nonneg ..) _)] at hz


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
