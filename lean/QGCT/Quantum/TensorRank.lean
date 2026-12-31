module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix rank across a tensor cut

Every finite matrix factors through its image. Splitting the two maps
also exhibits an identity of exactly that size as a two-sided compression.
Applying each construction to both tensor factors gives multiplicativity,
including rectangular factors of rank zero.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker

namespace QGCT.Quantum.TensorCut

variable {K A B C D : Type*} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D]

theorem resolution (M : Matrix A B K) :
    ∃ (L : Matrix A (Fin M.rank) K) (R : Matrix (Fin M.rank) B K)
      (P : Matrix (Fin M.rank) A K) (Q : Matrix B (Fin M.rank) K),
      L * R = M ∧ P * M * Q = 1 := by
  classical
  rw [← finrank_range_mulVecLin]
  let f := M.mulVecLin
  let e := (Module.finBasis K (LinearMap.range f)).equivFun
  let i := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let j := e.toLinearMap.comp f.rangeRestrict
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have hj : Function.Surjective j := e.surjective.comp f.surjective_rangeRestrict
  have he : i.comp j = f := by
    ext v a
    simp [i,j]
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨q,hq⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
  refine ⟨i.toMatrix',j.toMatrix',p.toMatrix',q.toMatrix',?_,?_⟩
  · apply Matrix.mulVecLin_injective
    rw [mulVecLin_mul,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix']
    exact he
  apply Matrix.mulVecLin_injective
  rw [mulVecLin_mul,mulVecLin_mul,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix',mulVecLin_one]
  change (p.comp f).comp q = _
  refine (congrArg (fun w => (p.comp w).comp q) he.symm).trans ?_
  rw [← LinearMap.comp_assoc,hp,LinearMap.id_comp,hq]

theorem positive_rank {M : Matrix A B K} (h : M ≠ 0) : 0 < M.rank := by
  obtain ⟨L,R,_,_,he,_⟩ := resolution M
  by_contra! hz
  have : IsEmpty (Fin M.rank) := ⟨fun x => Nat.not_lt_of_ge (hz.trans (Nat.zero_le _)) x.isLt⟩
  exact h (he.symm.trans (by ext; simp [Matrix.mul_apply]))

theorem kronecker_rank (M : Matrix A B K) (N : Matrix C D K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  obtain ⟨L,R,P,Q,h₁,h₂⟩ := resolution M
  obtain ⟨L',R',P',Q',h₁',h₂'⟩ := resolution N
  apply le_antisymm
  · have h : (L ⊗ₖ L') * (R ⊗ₖ R') = M ⊗ₖ N := by
      rw [← mul_kronecker_mul,h₁,h₁']
    have hr := (rank_mul_le_left (L ⊗ₖ L') (R ⊗ₖ R')).trans (rank_le_card_width _)
    simpa only [h,Fintype.card_prod,Fintype.card_fin] using hr
  have h : (P ⊗ₖ P') * (M ⊗ₖ N) * (Q ⊗ₖ Q') = 1 := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,h₂,h₂',one_kronecker_one]
  have hr := (rank_mul_le_left ((P ⊗ₖ P') * (M ⊗ₖ N)) (Q ⊗ₖ Q')).trans
    (rank_mul_le_right _ _)
  simpa only [h,rank_one,Fintype.card_prod,Fintype.card_fin] using hr

end QGCT.Quantum.TensorCut
