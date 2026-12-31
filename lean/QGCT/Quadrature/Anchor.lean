module

public import QGCT.Quadrature.Optimal
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Moving one label forces half the quadrature coefficients
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

variable {W A : Finset I} {a : I} {m : Finset I → ℂ}

/-- The same order on A must be tested with and without a in front.
Different A need not use consistent orders. -/
def Paired (W : Finset I) (a : I) (m : Finset I → ℂ) : Prop :=
  ∀ A ⊆ W, a ∉ A → ∃ L : List I, L.toFinset = A ∧
    expression W m (a :: L) = expression W m L

theorem translation (ha : a ∈ W) (h : Paired W a m)
    (hw : A ⊆ W) (hne : a ∉ A) : m (insert a A) = m A := by
  suffices ∀ n, ∀ U : Finset I, U ⊆ W → a ∉ U → (W \ U).card = n →
      m (insert a U) = m U from this _ A hw hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU he hn
    obtain ⟨L,hL,H⟩ := h U hU he
    simp only [expression,tails,List.toFinset_cons,hL,sdiff_insert] at H
    have hx : a ∈ W \ U := mem_sdiff.mpr ⟨ha,he⟩
    have uu (i : I) (hi : i ∈ (W \ U).erase a) :
        m (insert i (insert a U)) = m (insert i U) := by
      obtain ⟨hia,hi⟩ := mem_erase.mp hi
      rw [insert_comm]
      refine ih _ ?_ _ (insert_subset (mem_sdiff.mp hi).1 hU) (by simp [he,hia.symm]) rfl
      rw [← hn,sdiff_insert]
      exact card_erase_lt_of_mem hi
    rw [sum_congr rfl uu, ← sum_erase_add (W \ U) (fun i => m (insert i U)) hx] at H
    linear_combination -H

variable [Fintype I]

theorem anti_pair {S : Finset I} (ha : a ∈ W) (hs : a ∈ S)
    (h : Paired W a m) :
    ∑ A ∈ W.powerset, m A * parity S A = 0 := by
  have hp (A : Finset I) (hA : A ∈ (W.erase a).powerset) :
      m (insert a A) * parity S (insert a A) = -(m A * parity S A) := by
    have hu := mem_powerset.mp hA
    have hnt : a ∉ A := fun he => (mem_erase.mp (hu he)).1 rfl
    rw [translation ha h (hu.trans (erase_subset _ _)) hnt,symmetric S (insert a A),symmetric S A]
    simp [parity,walsh,prod_insert hnt,subsetBits,phaseSign,hs]
  calc
    _ = ∑ A ∈ (insert a (W.erase a)).powerset, m A * parity S A := by rw [insert_erase ha]
    _ = 0 := by
      rw [sum_powerset_insert (notMem_erase _ _),sum_congr rfl hp,sum_neg_distrib,add_neg_cancel]

/-- A formula gives the correct increment when one label is added.
It need not estimate either trace average correctly in isolation. -/
def Increment (W : Finset I) (a : I) (c : Finset I → ℂ) : Prop :=
  ∀ A ⊆ W, a ∉ A → ∃ L : List I, L.toFinset = A ∧
    (∑ S ∈ W.powerset, c S * traceAt W (a :: L) S) -
      (∑ S ∈ W.powerset, c S * traceAt W L S) = if A = ∅ then 1 else 0

theorem Increment.paired {c : Finset I → ℂ} (hc : Increment W a c) :
    Paired W a (fun A => moment W c A - unitMass A) := by
  intro U hu hnu
  obtain ⟨L,hL,he⟩ := hc U hu hnu
  refine ⟨L,hL,?_⟩
  simp only [traceAt,← expression_sum] at he
  rw [expression_sub,expression_sub,exact,exact]
  subst U
  simp only [List.toFinset_eq_empty_iff, List.cons_ne_nil, ↓reduceIte] at he ⊢
  change expression W (moment W c) (a :: L) - expression W (moment W c) L = _ at he
  split_ifs at * <;> linear_combination he

theorem increment_forces (ha : a ∈ W) {c : Finset I → ℂ} (hc : Increment W a c)
    {S : Finset I} (hs : S ⊆ W) (haS : a ∈ S) :
    c S = ((2 : ℂ) ^ W.card)⁻¹ := by
  have H := Increment.paired hc
  have e := anti_pair ha haS H
  simp only [sub_mul,sum_sub_distrib,inversion hs] at e
  have he : (∑ A ∈ W.powerset, unitMass A * parity S A) = 1 := by
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · simp [unitMass,parity,walsh,subsetBits,phaseSign]
    · intro A _ hA; simp [unitMass,hA]
  rw [he] at e
  apply mul_right_cancel₀ (pow_ne_zero W.card (by norm_num : (2 : ℂ) ≠ 0))
  rw [sub_eq_zero.mp e,inv_mul_cancel₀ (by simp)]
end QGCT.Quadrature
