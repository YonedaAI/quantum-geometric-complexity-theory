module

public import QGCT.TensorPricing.GraphOptimal
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Independent matrix copies

Rank is multiplicative for rectangular Kronecker products over any
field. Combining minimal bond factorizations gives one inequality.
Compressing each matrix to an identity of its rank gives the other.
This identifies the exact optimum for several copies contracted jointly
on a single arbitrary finite network.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace QGCT.TensorPricing

variable {K X Y U W : Type*} [Field K] [Fintype X] [Fintype Y]

/-- The factorization of a matrix through its rank has a left inverse
on the first factor and a right inverse on the second. -/
theorem restrict_to_identity (M : Matrix X Y K) :
    ∃ (P : Matrix (Fin M.rank) X K) (Q : Matrix Y (Fin M.rank) K), P * M * Q = 1 := by
  classical
  obtain ⟨L,R,he⟩ := carries_rank M
  have hl : L.rank = Fintype.card (Fin M.rank) := by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank he).trans_le (Matrix.rank_mul_le_left _ _)
  have hr : R.rank = Fintype.card (Fin M.rank) := by
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank he).trans_le (Matrix.rank_mul_le_right _ _)
  choose l hL using fun i =>
    Matrix.vecMul_surjective_iff_rank_eq_card.mpr hl ((1 : Matrix (Fin M.rank) (Fin M.rank) K) i)
  choose r hR using fun j =>
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
      (fun i => (1 : Matrix (Fin M.rank) (Fin M.rank) K) i j)
  let P := Matrix.of l
  let Q := (Matrix.of r)ᵀ
  have hp : P * L = 1 := by
    ext i j
    exact congrFun (hL i) j
  have hq : R * Q = 1 := by
    ext i j
    exact congrFun (hR j) i
  refine ⟨P,Q, (congrArg (fun A => P * A * Q) he).trans ?_⟩
  rw [← Matrix.mul_assoc P L R, hp, Matrix.one_mul, hq]

theorem rank_kronecker [Fintype U] [Fintype W] (M : Matrix X Y K) (N : Matrix U W K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  refine le_antisymm ?_ ?_
  · obtain ⟨L,R,hm⟩ := carries_rank M
    obtain ⟨P,Q,hn⟩ := carries_rank N
    have he : M ⊗ₖ N = (L ⊗ₖ P) * (R ⊗ₖ Q) :=
      (congrArg₂ (fun A B => A ⊗ₖ B) hm hn).trans (Matrix.mul_kronecker_mul _ _ _ _)
    rw [he]
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      rank_le_shared_index (L ⊗ₖ P) (R ⊗ₖ Q)
  · obtain ⟨L,R,hm⟩ := restrict_to_identity M
    obtain ⟨P,Q,hn⟩ := restrict_to_identity N
    have he : (L ⊗ₖ P) * (M ⊗ₖ N) * (R ⊗ₖ Q) = 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hm, hn,
        Matrix.one_kronecker_one]
    have hu := (Matrix.rank_mul_le_left ((L ⊗ₖ P) * (M ⊗ₖ N)) (R ⊗ₖ Q)).trans
      (Matrix.rank_mul_le_right _ _)
    rwa [he, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu

/-- `n` copies grouped by site. Each input is a tuple of labels. -/
def matrixCopies (M : Matrix X Y K) (n : ℕ) : Matrix (Fin n → X) (Fin n → Y) K :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

omit [Fintype X] [Fintype Y] in
theorem matrixCopies_succ (M : Matrix X Y K) (n : ℕ) :
    (matrixCopies M (n + 1)).submatrix (Fin.consEquiv (fun _ => X))
      (Fin.consEquiv (fun _ => Y)) = M ⊗ₖ matrixCopies M n := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [matrixCopies, Fin.prod_univ_succ]

@[simp] theorem rank_matrixCopies (M : Matrix X Y K) (n : ℕ) :
    (matrixCopies M n).rank = M.rank ^ n := by
  classical
  induction n with
  | zero =>
    have he : (matrixCopies M 0).submatrix (Equiv.ofUnique Unit _) (Equiv.ofUnique Unit _) = 1 := by
      ext i j
      simp [matrixCopies]
    have hr := congrArg Matrix.rank he
    rwa [Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_unit, ← pow_zero M.rank] at hr
  | succ n ih =>
    have hr := congrArg Matrix.rank (matrixCopies_succ M n)
    rwa [Matrix.rank_submatrix, rank_kronecker, ih, ← pow_succ'] at hr

variable {P : Type*} [PseudoMetricSpace P]

theorem optimal_networkPrice_copies (a b : P) (M : Matrix X Y K) (n : ℕ) :
    IsLeast (networkPrices a b (matrixCopies M n)) (n * twoSitePrice a b M) := by
  have he := optimal_networkPrice a b (matrixCopies M n)
  rwa [twoSitePrice, rank_matrixCopies, bits_pow, mul_left_comm] at he

theorem optimal_binaryNetworkPrice_copies (a b : P) (M : Matrix X Y K) (n : ℕ) :
    IsLeast (binaryNetworkPrices a b (matrixCopies M n))
      (dist a b * Nat.clog 2 (M.rank ^ n)) := by
  simpa only [rank_matrixCopies] using optimal_binaryNetworkPrice a b (matrixCopies M n)

end QGCT.TensorPricing
