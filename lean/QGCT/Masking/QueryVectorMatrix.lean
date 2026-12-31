module

public import QGCT.Masking.QueryVectorSpaces
public import QGCT.Masking.BinaryField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank after arbitrary corrections in a prescribed column space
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

section LinearAlgebra

variable {R I J L : Type*} [Field R] [Fintype J] [Fintype L]
    {M : Matrix I J R} {N : Matrix I L R}

/-- The columns of `M` remain independent modulo the span of the columns of `N`. -/
def IndependentMod (M : Matrix I J R) (N : Matrix I L R) :=
  ∀ u v, M.mulVec u = N.mulVec v → u = 0

theorem IndependentMod.injective (h : IndependentMod M N) :
    Function.Injective M.mulVecLin := by
  intro x y e
  apply sub_eq_zero.mp
  apply h _ 0
  rw [Matrix.mulVec_sub, Matrix.mulVec_zero, sub_eq_zero]
  exact e

theorem IndependentMod.full (h : IndependentMod M N) : M.rank = Fintype.card J := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj h.injective,
    Module.finrank_pi]

theorem IndependentMod.disjoint (h : IndependentMod M N) :
    _root_.Disjoint (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u,rfl⟩ ⟨v,e⟩
  rw [h u v e.symm,map_zero]

theorem range_joint (M : Matrix I J R) (N : Matrix I L R) :
    LinearMap.range (M.fromCols N).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
  ext x
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨u ∘ Sum.inl,rfl⟩,_,⟨u ∘ Sum.inr,rfl⟩,(Matrix.fromCols_mulVec M N u).symm⟩
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    refine ⟨Sum.elim u v,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.fromCols_mulVec]
    rfl

theorem IndependentMod.joint [Fintype I] (h : IndependentMod M N) :
    (M.fromCols N).rank = Fintype.card J + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, range_joint]
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  rwa [h.disjoint.eq_bot, finrank_bot,add_zero,Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin,h.full] at he

theorem IndependentMod.correct (h : IndependentMod M N) (D : Matrix L J R) :
    IndependentMod (M + N*D) N := by
  intro u v he
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at he
  apply h _ (v - D.mulVec u)
  rw [Matrix.mulVec_sub]
  exact eq_sub_of_add_eq he

end LinearAlgebra

def binary (F : BitString n → BitString j) : Matrix (BitString n) (Fin j) (ZMod 2) :=
  Matrix.of fun x i => bit (F x i)

def project (z : Fin j → ZMod 2) : BooleanFunction j :=
  fun x => bit.symm (∑ i, bit (x i) * z i)

theorem project_linear (z : Fin j → ZMod 2) : LinearPhase (project z) := by
  intro x y
  simp only [project, shift, bit_xor, add_mul, sum_add_distrib, bit_add, Bool.xor_comm]

theorem project_component {z : Fin j → ZMod 2} (hz : z ≠ 0) :
    Component (project z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  refine ⟨project_linear _,fun t => decide (t=i),?_⟩
  rw [project]
  rw [sum_eq_single i]
  · simp only [decide_true, bit_true, one_mul]
    by_contra h
    apply hi
    apply bit.symm.injective
    simpa using Bool.eq_false_iff.mpr h
  · intro a _ ha
    simp [ha]
  · simp

theorem binary_apply (F : BitString n → BitString j) (z : Fin j → ZMod 2) (x : BitString n) :
    (binary F).mulVec z x = bit ((project z ∘ F) x) := by
  simp [binary,Matrix.mulVec,dotProduct,project]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
