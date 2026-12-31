module

public import QGCT.Masking.QueryVectorGLScaled
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Cyclically invariant idempotents and invariant lines in their ranges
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

namespace CyclicProjection

variable {σ : Equiv.Perm I} {P A B : Matrix I I ℂ}

def Stable (σ : Equiv.Perm I) (A : Matrix I I ℂ) :=
  ∀ y x, A (σ y) (σ x) = A y x

omit [Fintype I] [DecidableEq I] in
theorem Stable.sub (hA : Stable σ A) (hB : Stable σ B) : Stable σ (A-B) :=
  fun y x => by simp [hA y x,hB y x]

omit [Fintype I] [DecidableEq I] in
theorem Stable.add (hA : Stable σ A) (hB : Stable σ B) : Stable σ (A+B) :=
  fun y x => by simp [hA y x,hB y x]

omit [Fintype I] [DecidableEq I] in
theorem Stable.smul (hA : Stable σ A) (z : ℂ) : Stable σ (z • A) :=
  fun y x => by simp [hA y x]

omit [Fintype I] in
theorem stable_one (σ : Equiv.Perm I) : Stable σ 1 :=
  fun y x => by simp [Matrix.one_apply]

omit [DecidableEq I] in
theorem Stable.mul (hA : Stable σ A) (hB : Stable σ B) : Stable σ (A*B) := by
  intro y x
  simp only [Matrix.mul_apply]
  exact (Fintype.sum_equiv σ _ _ (fun i => by rw [hA,hB])).symm

theorem Stable.commutes (hA : Stable σ A) : Commute A (basisMap ℂ σ) := by
  change A * _ = _ * A
  ext y x
  obtain ⟨y,rfl⟩ := σ.surjective y
  rw [mul_basisMap_apply,hA,Matrix.mul_apply]
  simp [ite_mul]

omit [DecidableEq I] in
theorem projected_trace (hP : P*P=P) : P.trace = (P.rank:ℂ) := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = _
    rw [← Matrix.mulVecLin_mul,hP]
  rw [← Matrix.trace_mulVecLin_eq,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace,Matrix.finrank_range_mulVecLin]

omit [DecidableEq I] in
theorem Stable.action (hP : Stable σ P) (x : I → ℂ) : P *ᵥ (x ∘ σ) = (P *ᵥ x) ∘ σ := by
  funext i
  rw [Function.comp_apply,Matrix.mulVec,Matrix.mulVec]
  exact Fintype.sum_equiv σ _ _ (fun j => by simp only [hP _ _,Function.comp_apply])

omit [DecidableEq I] in
theorem Stable.line (hP : Stable σ P) (hi : P*P=P) (ht : P.trace ≠ 0) :
    ∃ x : I → ℂ, x≠0 ∧ P *ᵥ x=x ∧ ∃ z : ℂ, z ≠ 0 ∧ ∀ i, x (σ i) = z * x i := by
  let R := P.mulVecLin.range
  have hr : Module.finrank ℂ R ≠ 0 := by
    unfold R
    rw [Matrix.finrank_range_mulVecLin]
    exact fun h => ht (by rw [projected_trace hi,h,Nat.cast_zero])
  have : Nontrivial R := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hr)
  let T : Module.End ℂ (I → ℂ) := {
    toFun x := x ∘ σ
    map_add' x y := rfl
    map_smul' c x := rfl }
  have hp : ∀ x ∈ R, T x ∈ R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x ∘ σ,hP.action x⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict hp)
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff] at hx
  have hn : (x:I → ℂ)≠0 := fun he => hx.2 (Subtype.ext he)
  have hs (i : I) : (x:I → ℂ) (σ i) = z * (x:I → ℂ) i :=
    congrFun (congrArg Subtype.val hx.1) i
  refine ⟨x,hn,?_,z,?_,hs⟩
  · obtain ⟨y,hy⟩ := x.property
    rw [← hy,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hi]
  intro he
  apply hn
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [hs,he,zero_mul,Pi.zero_apply]


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
