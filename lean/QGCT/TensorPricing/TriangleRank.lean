module

public import QGCT.TensorPricing.Triangle
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Split-vertex flattening and rigidity at the threshold

A saturated output map can be inverted on its two bond indices. Split the
two indices across the other parties. The resulting matrix is simultaneously
a product through the opposite bond and block diagonal. Thus the sum of
the ranks of the inverse images of the output basis is bounded by that bond
dimension. At equality each such inverse image is a product vector.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset Module

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I : Type*} [Field K]

section LinearAlgebra

variable [Fintype S] [Fintype I] [DecidableEq I]

theorem blockDiagonal_mulVec (D : I → Matrix P S K) (v : S × I → K) (p : P) (i : I) :
    (blockDiagonal D *ᵥ v) (p, i) = (D i *ᵥ fun s => v (s, i)) p := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

/-- Rank additivity by a linear equivalence of the image with the product
of the images of the blocks, including rectangular blocks. -/
theorem rank_blockDiagonal (D : I → Matrix P S K) :
    (blockDiagonal D).rank = ∑ i, (D i).rank := by
  let f : (∀ i, LinearMap.range (D i).mulVecLin) →ₗ[K] (P × I → K) :=
    { toFun := fun x a => (x a.2).val a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : ∀ x, f x ∈ LinearMap.range (blockDiagonal D).mulVecLin := by
    intro x
    choose v hv using fun i => (x i).property
    refine ⟨fun a => v a.2 a.1, ?_⟩
    funext a
    rw [Matrix.mulVecLin_apply, blockDiagonal_mulVec]
    exact congrFun (hv a.2) a.1
  let e := f.codRestrict _ hf
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      funext i
      apply Subtype.ext
      funext p
      exact congrArg (fun z => z.val (p, i)) h
    · rintro ⟨y, v, rfl⟩
      refine ⟨fun i => ⟨_, fun s => v (s,i), rfl⟩, ?_⟩
      apply Subtype.ext
      funext a
      exact (blockDiagonal_mulVec D v a.1 a.2).symm
  have h := (LinearEquiv.ofBijective e he).finrank_eq
  rw [Module.finrank_pi_fintype] at h
  simpa only [Matrix.finrank_range_mulVecLin] using h.symm

omit [Fintype I] [DecidableEq I] in
theorem rank_pos_of_ne_zero (D : Matrix P S K) (h : D ≠ 0) : 0 < D.rank := by
  by_contra! hz
  have he : D.rank = 0 := Nat.eq_zero_of_le_zero hz
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at he
  exact h (Matrix.mulVecLin_injective (he.trans Matrix.mulVecLin_zero.symm))

omit [Fintype I] [DecidableEq I] in
/-- A rank-at-most-one matrix splits into two coordinate vectors. -/
theorem factors_of_rank_le_one (D : Matrix P S K) (h : D.rank ≤ 1) :
    ∃ (u : P → K) (v : S → K), ∀ p s, D p s = u p * v s := by
  classical
  rw [← Matrix.finrank_range_mulVecLin] at h
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp h
  have hcol (s : S) : D.col s ∈ LinearMap.range D.mulVecLin :=
    ⟨Pi.single s 1, Matrix.mulVec_single_one D s⟩
  choose v hv using fun s => hu ⟨D.col s, hcol s⟩
  refine ⟨u.val, v, fun p s => ?_⟩
  have he := congrArg (fun x => x.val p) (hv s)
  exact he.symm.trans (mul_comm _ _)

end LinearAlgebra

/-- The residual two-leg matrix for fixed outputs of the other two parties. -/
def slice [Fintype Q] (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) (j k : I) :
    Matrix P S K := Matrix.of fun p s => block B C j k (p,s)

/-- Flatten by placing the first open leg with the second output and the
second open leg with the third output. -/
def splitMatrix [Fintype Q] (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) :
    Matrix (P × I) (S × I) K :=
  Matrix.of fun x y => block B C x.2 y.2 (x.1, y.1)

variable [Fintype P] [Fintype S] [Fintype Q] [Fintype I]

omit [Fintype P] in
theorem splitMatrix_rank_le (B : Matrix I (P × Q) K) (C : Matrix I (S × Q) K) :
    (splitMatrix B C).rank ≤ Fintype.card Q := by
  let L : Matrix (P × I) Q K := Matrix.of fun x t => B x.2 (x.1, t)
  let M : Matrix Q (S × I) K := Matrix.of fun t y => C y.2 (y.1, t)
  have he : splitMatrix B C = L * M := rfl
  rw [he]
  exact (Matrix.rank_mul_le_left L M).trans L.rank_le_card_width

variable [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

theorem Extracts.splitMatrix_eq (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S) :
    splitMatrix B C = blockDiagonal fun i => slice B C i i := by
  ext ⟨p, i⟩ ⟨s, j⟩
  by_cases he : i = j
  · subst j
    simp [splitMatrix, slice, blockDiagonal_apply]
  · simp [splitMatrix, blockDiagonal_apply, he, h.offdiag_zero hsat he]

theorem Extracts.sum_slice_rank_le (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S) :
    (∑ i, (slice B C i i).rank) ≤ Fintype.card Q := by
  rw [← rank_blockDiagonal, ← h.splitMatrix_eq hsat]
  exact splitMatrix_rank_le B C

omit [Fintype I] in
theorem Extracts.diagonal_slice_rank_pos (h : Extracts A B C) (i : I) :
    0 < (slice B C i i).rank := by
  apply rank_pos_of_ne_zero
  intro he
  apply h.diag_ne_zero i
  funext x
  exact congrArg (fun M => M x.1 x.2) he

theorem Extracts.slice_rank_one (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S)
    (hq : Fintype.card Q = Fintype.card I) (i : I) :
    (slice B C i i).rank = 1 := by
  have hpos := h.diagonal_slice_rank_pos i
  by_contra hne
  have hlt : (∑ _ : I, 1) < ∑ j, (slice B C j j).rank :=
    sum_lt_sum (fun j _ => h.diagonal_slice_rank_pos j)
      ⟨i, mem_univ i, by omega⟩
  have hle := h.sum_slice_rank_le hsat
  rw [hq] at hle
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hlt
  exact hlt.not_ge hle

/-- At the threshold each column of the inverse terminal map is separable. -/
theorem Extracts.inverse_columns_factor (h : Extracts A B C)
    (hsat : Fintype.card I = Fintype.card P * Fintype.card S)
    (hq : Fintype.card Q = Fintype.card I) (i : I) :
    ∃ (u : P → K) (v : S → K), ∀ p s, diagonalBlocks B C (p,s) i = u p * v s :=
  factors_of_rank_le_one _ (h.slice_rank_one hsat hq i).le

end QGCT.TensorPricing.Triangle
