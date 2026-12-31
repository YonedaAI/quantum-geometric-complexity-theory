module

public import QGCT.Masking.QueryVectorGLUnitary
public import QGCT.Masking.RigidityFourier

/-!
# Slotwise Walsh bases for the output labels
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

/-- A square sign table with orthogonal rows. -/
structure SignTable (J : Type*) [Fintype J] where
  entry : J → J → ℂ
  sq : ∀ t x, entry t x * entry t x = 1
  gram : ∀ t s, ∑ x, entry t x * entry s x = if t = s then (Fintype.card J : ℂ) else 0

namespace SignTable

variable {L : Type*} [Fintype L] [DecidableEq L]

def signs (a x : L → BitString j) : ℂ := ∏ i, (Rigidity.chi (a i) (x i) : ℂ)

omit [DecidableEq L] in
theorem signs_perm (π : Equiv.Perm L) (a x : L → BitString j) :
    signs (a ∘ π) (x ∘ π) = signs a x := by
  unfold signs
  exact Equiv.prod_comp π (fun i => (Rigidity.chi (a i) (x i) : ℂ))

def walsh (L : Type*) [Fintype L] [DecidableEq L] (j : ℕ) :
    SignTable (L → BitString j) where
  entry := signs
  sq a x := by simp [signs,← prod_mul_distrib,← Int.cast_mul]
  gram a b := by
    have he (u v : BitString j) : ∑ x, (Rigidity.chi u x : ℂ) * Rigidity.chi v x =
        if u = v then (2:ℂ)^j else 0 := by exact_mod_cast Rigidity.orthogonality u v
    have hh := Fintype.prod_sum (fun (i : L) (x : BitString j) =>
      (Rigidity.chi (a i) x : ℂ) * Rigidity.chi (b i) x)
    simp only [signs,← prod_mul_distrib]
    rw [← hh]
    simp only [he,prod_ite_zero]
    simp [funext_iff,BitString]

end SignTable


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
