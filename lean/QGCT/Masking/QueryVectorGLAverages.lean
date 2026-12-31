module

public import QGCT.Masking.QueryVectorGLPrescribe

/-!
# Averaging and lifting along the fibers of a finite quotient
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

variable [Fintype J] [DecidableEq J] {π : I → J}

def inclusion (π : I → J) : Matrix I J ℂ :=
  (basisMap ℂ π)ᵀ

def average (π : I → J) : Matrix J I ℂ :=
  Matrix.of fun t i => if π i=t then (#(labelClass π t):ℂ)⁻¹ else 0

omit [DecidableEq I] [Fintype J] in
theorem class_pos (hπ : Function.Surjective π) (t : J) :
    0 < #(labelClass π t) := by
  obtain ⟨x,rfl⟩ := hπ t
  exact card_pos.mpr ⟨x,by simp [labelClass]⟩

omit [DecidableEq I] [Fintype J] in
theorem average_inclusion (hπ : Function.Surjective π) :
    average π * inclusion π = 1 := by
  ext t s
  rw [Matrix.mul_apply,Matrix.one_apply]
  let a := (#(labelClass π t):ℂ)⁻¹
  have he (i : I) : average π t i * inclusion π i s =
      if π i=t then (if t=s then a else 0) else 0 := by
    by_cases h : π i=t
    · by_cases hs : t=s
      · simp [average,inclusion,h,hs,a]
      simp [average,inclusion,h,hs,Ne.symm hs]
    simp [average,h]
  have hp := class_pos hπ t
  simp only [he]
  rw [← sum_filter]
  change ∑ _i ∈ labelClass π t, (if t=s then a else 0) = _
  rw [sum_const,nsmul_eq_mul]
  split
  · exact mul_inv_cancel₀ (by positivity)
  simp

def fromQuotient (π : I → J) (A : Matrix J J ℂ) : Matrix I I ℂ :=
  inclusion π * A * average π

omit [DecidableEq I] in
theorem quotient_apply (π : I → J) (A : Matrix J J ℂ) (y x : I) :
    fromQuotient π A y x = A (π y) (π x) * (#(labelClass π (π x)):ℂ)⁻¹ := by
  simp [fromQuotient,Matrix.mul_apply,inclusion,average,mul_ite,ite_mul]

omit [DecidableEq I] in
theorem quotient_stable (hs : ∀ i, π (σ i)=π i) (A : Matrix J J ℂ) :
    Stable σ (fromQuotient π A) := by
  intro y x
  rw [quotient_apply,quotient_apply,hs,hs]

omit [DecidableEq I] in
theorem quotient_mul (hπ : Function.Surjective π) (A B : Matrix J J ℂ) :
    fromQuotient π A * fromQuotient π B = fromQuotient π (A*B) := by
  simp only [fromQuotient,Matrix.mul_assoc,← Matrix.mul_assoc (average π),
    average_inclusion hπ,Matrix.one_mul]

omit [DecidableEq I] in
theorem quotient_trace (hπ : Function.Surjective π) (A : Matrix J J ℂ) :
    (fromQuotient π A).trace = A.trace := by
  rw [fromQuotient,Matrix.trace_mul_comm,← Matrix.mul_assoc,average_inclusion hπ,Matrix.one_mul]

theorem complement (hπ : Function.Surjective π) (hs : ∀ i, π (σ i)=π i) :
    let P := 1 - fromQuotient π 1
    Stable σ P ∧ P*P=P ∧ P.trace=(Fintype.card I:ℂ)-Fintype.card J ∧
      ∀ A : Matrix J J ℂ, P*fromQuotient π A=0 ∧ fromQuotient π A * P=0 := by
  dsimp only
  refine ⟨(stable_one σ).sub (quotient_stable hs 1),?_,?_,fun A => ?_⟩
  · rw [sub_mul,one_mul,mul_sub,mul_one,quotient_mul hπ,one_mul,sub_self,sub_zero]
  · rw [Matrix.trace_sub,quotient_trace hπ,Matrix.trace_one,Matrix.trace_one]
  rw [sub_mul,one_mul,quotient_mul hπ,one_mul,mul_sub,mul_one,
    quotient_mul hπ,mul_one,sub_self]
  exact ⟨rfl,rfl⟩


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
