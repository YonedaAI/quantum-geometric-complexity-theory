module

public import QGCT.Masking.QueryVectorGLMinimum

/-!
# Exact half-distance for references that preserve copying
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

theorem copied_product {A B : GL I K} (ha : PreservesCopy A.val)
    (hb : PreservesCopy B.val) : PreservesCopy (A*B).val := by
  obtain ⟨e,rfl,_⟩ := (preservesCopy_iff_basisPerm A).mp ha
  obtain ⟨f,rfl,_⟩ := (preservesCopy_iff_basisPerm B).mp hb
  rw [← map_mul,basisPerm_val]
  exact preservesCopy_basisMap _

theorem LabelSupport.copy_lower [Fintype J] (hu : LabelSupport F G U.val)
    {B : GL I K} (hv : Avoids F G B.val) (hb : PreservesCopy B.val) :
    Fintype.card I ≤ 2*(U.val-B.val).rank := by
  obtain ⟨e,rfl,_⟩ := (preservesCopy_iff_basisPerm B).mp hb
  rw [basisPerm_val]
  apply le_trans _ (hu.distance e)
  rw [← card_univ]
  apply card_le_card
  intro x _
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun he => ?_⟩
  have hz := hv x (e x) he
  simp at hz

theorem LabelSupport.copy_flip (hu : LabelSupport F G U.val)
    (ρ : Equiv.Perm I) (hi : Function.Involutive ρ) (hv : ∀ x, F x ≠ F (ρ x)) :
    Avoids F G (U*basisPerm K ρ).val ∧
      2*(U.val-(U*basisPerm K ρ).val).rank ≤ Fintype.card I := by
  constructor
  · apply hu.multiply_avoids
    intro x y he
    have hs : y≠ρ x := fun h => hv x (h ▸ he)
    simp [hs]
  have hh : U.val-(U*basisPerm K ρ).val = (-U.val)*(basisMap K ρ - 1) := by
    rw [neg_mul,mul_sub,mul_one,neg_sub]
    rfl
  rw [hh]
  apply (Nat.mul_le_mul_left _ (Matrix.rank_mul_le_right ..)).trans
  rw [involution_rank _ hi]
  exact card_le_univ _

variable {c : ℕ}

theorem UniformLabels.flip {F : BitString n → BitString j}
    (hf : UniformLabels F c) (hj : 0<j) :
    ∃ e : Equiv.Perm (BitString n), Function.Involutive e ∧ ∀ x, F x ≠ F (e x) := by
  obtain ⟨e,he⟩ := hf.chart
  let f := fun x => e.symm ((fun i => !(F x i)), (e x).2)
  have hi (x) : F (f x) = fun i => !(F x i) := by rw [← he];simp [f]
  have hh : Function.Involutive f := by
    intro x
    apply e.injective
    rw [show f (f x) = e.symm (_,_) from rfl,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      simp [hi,he]
    simp [f]
  refine ⟨hh.toPerm _,hh,fun x hx => ?_⟩
  change F x = F (f x) at hx
  rw [hi] at hx
  have hu := congrFun hx ⟨0,hj⟩
  exact (Bool.not_eq_self _).mp hu.symm


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
