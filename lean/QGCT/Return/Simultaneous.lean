module

public import QGCT.Return.Measurements

/-!
# A single permutation attains all five extrema for the same pair of tables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity
open FiniteField QGCT.Langlands.Arithmetic QGCT.Cycles QGCT.Cycles.Switching
variable {X α : Type*} [Fintype X] [DecidableEq X]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

open QGCT.TensorPricing
variable {E : Type*} [PseudoMetricSpace E]
variable {D : Network Unit X} {s z : X} {S : Set Unit}

theorem raw_eq {U : GL (Sites D z) ℂ} {a : ℕ}
    (hu : Respects D s z S U) (hr : (residual D z U).rank = lap D z * a) :
    (U.val-1).rank = base D + a := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < lap D z from Nat.succ_pos _)
  rw [← shift hu,hr,Nat.mul_add,Nat.add_comm]

def Wins (D : Network Unit X) (s z : X) (x y : E) (ok : Prop) (U : GL (Sites D z) ℂ) :=
  compatible k p D s z U ∧ U.valᴴ * U.val = 1 ∧
  U.val ^ period D z = 1 ∧
  (U.val - 1).rank = base D + (if ok then 0 else 1) ∧
  (residual D z U).rank = (if ok then 0 else lap D z) ∧
  atState (U.val ^ lap D z) (0,some s) = (if ok then 1 else 0) ∧
  IsLeast (networkPrices x y (residual D z U)) (if ok then 0 else dist x y * bits (lap D z)) ∧
  signal (Fintype.card k) (U.val ^ lap D z) =
    (Fintype.card k:ℝ) * ((Fintype.card (Sites D z):ℝ) -
       2*((if ok then 0 else lap D z : ℕ):ℝ))

theorem wins (D : Network Unit X) (s z : X) (x y : E) :
    ∃ σ : Equiv.Perm (Sites D z), Wins k p D s z x y (z ∈ reach Set.univ D {s})
      (basisPerm ℂ σ) := by
  by_cases h : z ∈ reach Set.univ D {s}
  · obtain ⟨σ,hu,hp⟩ := opened h
    have hh : (basisPerm ℂ σ).val ^ period D z = 1 := by rw [period,pow_add,hp,one_mul]
    have hr : (residual D z (basisPerm ℂ σ)).rank = 0 := by
      rw [residual,hp,sub_self,Matrix.rank_zero]
    refine ⟨σ,(compatible_iff k p D s z _).mpr hu,unitary_basis _,hh,?_,?_,?_,?_,?_⟩
    · rw [ite_eq_left h]
      exact raw_eq hu (by rw [hr,mul_zero])
    · rw [ite_eq_left h,hr]
    · rw [hp,ite_eq_left h];simp [atState]
    · have hm := optimal_networkPrice x y (residual D z (basisPerm ℂ σ))
      rw [twoSitePrice,hr] at hm
      rw [ite_eq_left h]
      simpa [bits] using hm
    rw [formula _ hh,hr,ite_eq_left h]
  obtain ⟨σ,hu,hp,hr⟩ := realizes D s z Set.univ
  rw [ite_eq_right h] at hr
  refine ⟨σ,(compatible_iff k p D s z _).mpr hu,unitary_basis _,hp,?_,?_,?_,?_,?_⟩
  · rw [ite_eq_right h]
    exact raw_eq hu (by rw [hr,mul_one])
  · rw [ite_eq_right h,hr]
  · rw [atState,blocked h hu,ite_eq_right h];simp
  · have hm := optimal_networkPrice x y (residual D z (basisPerm ℂ σ))
    rw [twoSitePrice,hr] at hm
    rw [ite_eq_right h]
    exact hm
  rw [formula _ hp,hr,ite_eq_right h]
end QGCT.Return
