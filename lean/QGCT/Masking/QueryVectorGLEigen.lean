module

public import QGCT.Masking.QueryVectorGLCosts
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# A rank bound from the eigenvalues of a compressed operator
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

/-- Uniform cap on absolute eigenvalues, without diagonalizability. -/
def EigenCap (A : Matrix I I ℂ) (q : ℝ) :=
  ∀ z : ℂ, ∀ x : I → ℂ, x ≠ 0 → A *ᵥ x = z • x → ‖z‖ ≤ q

variable {q : ℝ} {A : Matrix I I ℂ}

theorem root_bound (L : Multiset ℂ) (h : ∀ z ∈ L, ‖z‖ ≤ q) :
    ‖L.sum‖ ≤ L.card * q := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons z L ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    apply (norm_add_le ..).trans
    linarith only [h z (by simp),ih (fun w hw => h w (by simp [hw]))]

theorem EigenCap.trace_le (h : EigenCap A q) :
    ‖A.trace‖ ≤ Fintype.card I * q := by
  have ht : A.charpoly.roots.card = Fintype.card I := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.trace_eq_sum_roots_charpoly,← ht]
  apply root_bound
  intro z hz
  have he : Module.End.HasEigenvalue A.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at hx
  exact h z x hx.2 hx.1

omit [DecidableEq I] in
theorem EigenCap.exchange [Fintype J] {X : Matrix I J ℂ} {Y : Matrix J I ℂ}
    (h : EigenCap (X * Y) q) (hq : 0≤q) :
    EigenCap (Y * X) q := by
  intro z x hx he
  by_cases hz : z = 0
  · simpa [hz] using hq
  rw [← Matrix.mulVec_mulVec] at he
  have hv : X *ᵥ x ≠ 0 := by
    intro hl
    rw [hl,Matrix.mulVec_zero] at he
    exact smul_ne_zero hz hx he.symm
  apply h z _ hv
  rw [← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]

omit [DecidableEq I] in
theorem EigenCap.trace_rank (h : EigenCap A q) (hp : 0≤q) :
    ‖A.trace‖ ≤ A.rank * q := by
  obtain ⟨X,Y,he⟩ := QGCT.TensorPricing.carries_rank A
  have hx : EigenCap (X*Y) q := he ▸ h
  have ht := (hx.exchange hp).trace_le
  rw [Matrix.trace_mul_comm,← he,Fintype.card_fin] at ht
  exact ht

theorem EigenCap.sub_one (h : EigenCap A q) : EigenCap (1-A) (1+q) := by
  intro z x hx he
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at he
  have hv : A *ᵥ x = (1-z) • x := by
    rw [sub_smul,one_smul,← he,sub_sub_cancel]
  calc
    _ = ‖1-(1-z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖(1:ℂ)‖ + ‖1-z‖ := norm_sub_le ..
    _ ≤ _ := by rw [norm_one];gcongr;exact h _ _ hx hv


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
