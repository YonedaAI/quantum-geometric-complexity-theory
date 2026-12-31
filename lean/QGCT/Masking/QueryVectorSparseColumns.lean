module

public import QGCT.Masking.QueryVectorCentralizerCost

/-!
# Extracting errors from low-rank defects of sparse matrices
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

open QGCT.GeometricComplexity Matrix

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem sparse_rows (A : Matrix I J K) (k : ℕ)
    (h : ∀ j, #{i | A i j ≠ 0} ≤ k) :
    #{i | ∃ j, A i j ≠ 0} ≤ k*A.rank := by
  obtain ⟨ι,b,hb,hs,hi⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective b hb
  let D := univ.biUnion fun l => univ.filter fun i => A i (b l) ≠ 0
  have hr : Fintype.card ι = A.rank := by
    rw [← finrank_span_eq_card hi,hs,Matrix.finrank_span_range_col]
  have hd : #D ≤ k*A.rank := by
    apply (card_biUnion_le.trans (sum_le_sum (fun l _ => h (b l)))).trans
    simp [hr,mul_comm]
  apply le_trans _ hd
  apply card_le_card
  intro i hix
  obtain ⟨j,hj⟩ := (mem_filter.mp hix).2
  by_contra hn
  let e : (I → K) →ₗ[K] K := LinearMap.proj i
  have hp : Submodule.span K (Set.range (A.col ∘ b)) ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change A i (b l) = 0
    by_contra hh
    exact hn (mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  rw [hs] at hp
  exact hj (hp (Submodule.subset_span (Set.mem_range_self j)))

theorem sparse_diag (A : Matrix I I K) (k : ℕ)
    (h : ∀ j, #{i | A i j ≠ 0} ≤ k) :
    #{i | A i i ≠ 0} ≤ k*A.rank := by
  apply le_trans _ (sparse_rows A k h)
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,x,(mem_filter.mp hx).2⟩

/-- Any candidate matrix is allowed. A low-rank error and a low-rank
departure from the benchmark have additive effects on the defect. -/
theorem defect_bound (A B U P : Matrix I I K) :
    (P*A-B*P).rank ≤ (U*A-B*U).rank + 2*(U-P).rank := by
  have he : P*A-B*P = (U*A-B*U) - ((U-P)*A-B*(U-P)) := by
    rw [sub_mul,mul_sub]
    abel
  rw [he,two_mul]
  exact (operator_sub_rank _ _).trans (Nat.add_le_add_left
    ((operator_sub_rank _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))) _)

variable [DecidableEq I]

theorem perm_defect (A B : Matrix I I K) (π : Equiv.Perm I) :
    (basisMap K π*A - B*basisMap K π).submatrix π id = A - B.submatrix π π := by
  ext i j
  rw [Matrix.submatrix_apply,Matrix.sub_apply,mul_basisMap_apply,Matrix.mul_apply]
  simp only [basisMap_apply, π.injective.eq_iff,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true,Matrix.sub_apply,Matrix.submatrix_apply,id_eq]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
