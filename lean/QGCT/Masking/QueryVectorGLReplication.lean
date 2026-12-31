module

public import QGCT.Masking.QueryVectorGLDiagonal

/-!
# Replicating invariant idempotents inside uniform label classes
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

variable {M : Type*} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Matrix J J ℂ}

omit [DecidableEq I] in
theorem constant_diagonal (σ : Equiv.Perm I) {m : ℕ} (hm : 0<m)
    (hl : m<Fintype.card I) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ C.rank=m ∧
      ∀ i, C i i=(m:ℂ)/Fintype.card I := by
  have hn : 0<Fintype.card I := hm.trans hl
  have he : ∑ _i : I, (m:ℂ)/Fintype.card I=(m:ℂ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨C,hC,hi,hh⟩ := invariant_diagonal σ hm hl _ (fun _ => rfl) he
  refine ⟨C,hC,hi,?_,hh⟩
  apply Nat.cast_injective (R:=ℂ)
  rw [← projected_trace hi,← he]
  exact sum_congr rfl (fun i _ => hh i)

def replicated (e : I ≃ J × M) (A : Matrix J J ℂ) : Matrix I I ℂ :=
  Matrix.of fun y x => if (e y).2=(e x).2 then A (e y).1 (e x).1 else 0

omit [DecidableEq I] in
theorem replicated_sq (e : I ≃ J × M) (hi : A*A=A) :
    replicated e A * replicated e A = replicated e A := by
  ext y x
  let f := fun z : J × M =>
    (if (e y).2=z.2 then A (e y).1 z.1 else 0) *
      (if z.2=(e x).2 then A z.1 (e x).1 else 0)
  rw [Matrix.mul_apply]
  change ∑ i, f (e i) = _
  rw [Equiv.sum_comp e f,Fintype.sum_prod_type]
  by_cases h : (e y).2 = (e x).2
  · simpa [f,h,ite_mul,mul_ite,replicated,Matrix.mul_apply] using
      congrArg (fun B => B (e y).1 (e x).1) hi
  simp [f,h,ite_mul,mul_ite,replicated]

omit [DecidableEq I] in
theorem replicated_rank (e : I ≃ J × M) (hi : A*A=A) :
    (replicated e A).rank = A.rank * Fintype.card M := by
  apply Nat.cast_injective (R:=ℂ)
  rw [← projected_trace (replicated_sq e hi),Nat.cast_mul,← projected_trace hi]
  let f := fun t : J × M => A t.1 t.1
  have hl : (replicated e A).trace = ∑ i, f (e i) := by
    simp [Matrix.trace,Matrix.diag,replicated,f]
  rw [hl,Equiv.sum_comp e f,Fintype.sum_prod_type]
  simp [f,Matrix.trace,mul_comm,Finset.mul_sum]

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype M] in
theorem replicate_stable {τ : Equiv.Perm J} (e : I ≃ J × M)
    (hA : Stable τ A) (he : ∀ i, (e (σ i)).1 = τ (e i).1)
    (hz : ∀ i j, (e (σ i)).2 = (e (σ j)).2 ↔ (e i).2=(e j).2) :
    Stable σ (replicated e A) := by
  intro y x
  simp only [replicated,Matrix.of_apply,hz,he,hA _ _]


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
