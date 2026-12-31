module

public import QGCT.Return.Born
public import QGCT.Langlands.ArithmeticVerifier

/-!
# The first distinguishable return trace and the associated Euler coefficient
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open Langlands.Arithmetic PowerSeries

def signal (q : ℕ) (A : Matrix I I ℂ) := (coeff 1 (affineL q A)).re

theorem signal_of_square {A : Matrix I I ℂ} (q : ℕ) (h : A^2=1) :
    signal q A = q * ((Fintype.card I:ℝ) - 2 * ((A-1).rank:ℝ)) := by
  have ht := character h (by decide)
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,trace_one,
    pow_one] at ht
  have hs : A.trace = (Fintype.card I:ℂ) - 2*((A-1).rank:ℂ) := by
    norm_num at ht
    linear_combination ht
  rw [signal,coeff_one_affineL,hs]
  simp

variable [Fintype X] [DecidableEq X]
    {D : Network α X} {s z : X} {S : Set α}

def values (D : Network α X) (s z : X) (S : Set α) (q : ℕ) :=
  {v : ℝ | ∃ U : GL (Sites D z) ℂ, Respects D s z S U ∧
    U.val ^ (lap D z+lap D z) = 1 ∧ signal q (U.val ^ lap D z) = v}

theorem formula {U : GL (Sites D z) ℂ} (q : ℕ)
    (hp : U.val ^ (lap D z+lap D z) = 1) :
    signal q (U.val ^ lap D z) =
      q * ((Fintype.card (Sites D z):ℝ) - 2*((residual D z U).rank:ℝ)) :=
  signal_of_square q (by rw [sq,← pow_add,hp])

theorem peak (D : Network α X) (s z : X) (S : Set α) (q : ℕ) :
    IsGreatest (values D s z S q)
      (q * ((Fintype.card (Sites D z):ℝ) -
       2*((if z ∈ reach S D {s} then 0 else lap D z : ℕ):ℝ))) := by
  obtain ⟨σ,hs,hp,hr⟩ := realizes D s z S
  refine ⟨⟨_,hs,hp,?_⟩,?_⟩
  · rw [formula q hp,hr]
  rintro _ ⟨U,hu,hp,rfl⟩
  rw [formula q hp]
  have he := (turn_minimum ℂ D s z S).2
    (show (residual D z U).rank ∈ TurnRanks ℂ D s z S from ⟨U,hu,rfl⟩)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)) _)
    (Nat.cast_nonneg q)
end QGCT.Return
