module

public import QGCT.TensorPricing.TriangleRank

/-!
# A local rank estimate for arbitrary GHZ extraction

Fixing a single output of the second terminal gives a matrix `D : P × Q`.
The map from the third terminal to the first now factors through
`D ⊗ 1_S`. Its target is a rank-one matrix. Applying the rank inequality
for a product twice bounds the rank of every such `D`, including when no
terminal is saturated.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I : Type*} [Field K]

/-- One row of a terminal map, reshaped with its two incoming legs as axes. -/
def leg (B : Matrix I (P × Q) K) (j : I) : Matrix P Q K :=
  Matrix.of fun p t => B j (p, t)

theorem slice_eq_mul [Fintype Q]
    (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) (j k : I) :
    slice B C j k = leg B j * (leg C k)ᵀ := rfl

variable [Fintype S] [Fintype Q]

/-- A block-diagonal replication by the untouched bond. -/
theorem replicate_apply [DecidableEq S]
    (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) (j k : I) (x : P × S) :
    (blockDiagonal (fun _ : S => leg B j) * (flip C)ᵀ) x k = block B C j k x := by
  rcases x with ⟨p, s⟩
  simp [Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul,
    block, leg]

variable [Fintype P] [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

theorem Extracts.fixed_output [DecidableEq S] (h : Extracts A B C) (j : I) :
    A * (blockDiagonal (fun _ : S => leg B j) * (flip C)ᵀ) =
      vecMulVec (Pi.single j 1) (Pi.single j 1) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [replicate_apply]
  change (A *ᵥ block B C j k) i = _
  rw [h, vecMulVec_apply]
  by_cases he : i = j
  · subst i
    simp [Pi.single_apply, eq_comm]
  · simp [he, Pi.single_apply]

variable [Fintype I]

/-- The local rank bound `s rank(D) + 2r ≤ 1 + ps + qs`. -/
theorem Extracts.leg_rank_bound (h : Extracts A B C) (j : I) :
    Fintype.card S * (leg B j).rank + 2 * Fintype.card I ≤
      1 + Fintype.card P * Fintype.card S + Fintype.card Q * Fintype.card S := by
  classical
  let F := blockDiagonal (fun _ : S => leg B j)
  let T := (flip C)ᵀ
  have hT : T.rank = Fintype.card I := by
    rw [show T = (flip C)ᵀ from rfl, Matrix.rank_transpose]
    exact h.swapPS.swapSQ.swapPS.rank_left
  have hF : F.rank = Fintype.card S * (leg B j).rank := by
    rw [show F = _ from rfl, rank_blockDiagonal]
    simp
  have h1 := Matrix.rank_mul_ge F T
  have h2 := Matrix.rank_mul_ge A (F * T)
  have h3 : (A * (F * T)).rank ≤ 1 := by
    rw [show A * (F * T) = _ from h.fixed_output j]
    exact Matrix.rank_vecMulVec_le _ _
  rw [hF, hT, Fintype.card_prod] at h1
  rw [h.rank_left, Fintype.card_prod] at h2
  omega

theorem Extracts.slice_rank_bound (h : Extracts A B C) (j k : I) :
    Fintype.card S * (slice B C j k).rank + 2 * Fintype.card I ≤
      1 + Fintype.card P * Fintype.card S + Fintype.card Q * Fintype.card S := by
  rw [slice_eq_mul]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Matrix.rank_mul_le_left _ _)) _)
    (h.leg_rank_bound j)

theorem Extracts.slice_rank_le_one (h : Extracts A B C)
    (hsmall : 1 + Fintype.card P * Fintype.card S + Fintype.card Q * Fintype.card S <
      Fintype.card S * 2 + 2 * Fintype.card I) (j k : I) :
    (slice B C j k).rank ≤ 1 := by
  by_contra! hne
  have hle := Nat.mul_le_mul_left (Fintype.card S) (show 2 ≤ (slice B C j k).rank from hne)
  have hub := h.slice_rank_bound j k
  omega

end QGCT.TensorPricing.Triangle
