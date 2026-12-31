module

public import QGCT.Resilience.Characters

/-!
# A product that removes at least half the remaining indistinguishable pairs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

open Langlands.Arithmetic
variable {F : J → I → Bool} {U : Finset J}

/-- A test formed by multiplying any subset of the original signs. -/
def fused (F : J → I → Bool) (S : Finset J) :=
  parityProbe (fun i j => F j i) S

omit [Fintype I] in
theorem fused_sign (F : J → I → Bool) (S : Finset J) (i : I) :
    phaseSign (fused F S i) = sign F S i := phaseSign_parityProbe _ _ _

omit [Fintype I] in
theorem splits (h : DistinctOn F U) {i j : I} (hij : i ≠ j) :
    2 * (∑ S ∈ U.powerset, if fused F S i = fused F S j then 1 else 0) =
      U.powerset.card := by
  have aux (a b : Bool) : (2:ℂ) * (if a = b then 1 else 0) =
      1 + phaseSign a * phaseSign b := by
    cases a <;> cases b <;> norm_num [phaseSign]
  apply Nat.cast_injective (R:=ℂ)
  push_cast
  rw [Finset.mul_sum]
  simp only [aux,fused_sign,sum_add_distrib,character_sum h,ite_eq_right hij,
    sum_const,nsmul_eq_mul,mul_one,add_zero]

def remaining (F : J → I → Bool) (K : Finset (I × I)) (S : Finset J) :=
  K.filter fun z => fused F S z.1 = fused F S z.2

omit [Fintype I] in
theorem halves (h : DistinctOn F U) (K : Finset (I × I)) (hk : ∀ z ∈ K, z.1 ≠ z.2) :
    ∃ S ⊆ U, 2 * (remaining F K S).card ≤ K.card := by
  have eq : (∑ S ∈ U.powerset, 2 * (remaining F K S).card) =
      ∑ _S ∈ U.powerset, K.card := by
    simp only [remaining,card_filter,Finset.mul_sum]
    rw [sum_comm]
    simp only [←Finset.mul_sum]
    rw [Finset.mul_sum, sum_congr rfl (g:=fun _ => U.powerset.card) (fun z hz => splits h (hk z hz))]
    simp only [sum_const,smul_eq_mul,mul_comm]
  obtain ⟨S,hS,hs⟩ := exists_le_of_sum_le ⟨∅,mem_powerset.mpr (empty_subset _)⟩ eq.le
  exact ⟨S,mem_powerset.mp hS,hs⟩
end QGCT.Resilience
