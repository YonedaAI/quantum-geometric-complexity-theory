module

public import QGCT.Pairing.Survivors
public import QGCT.Langlands.ArithmeticOmission

/-!
# Ordered trace products on a variable witness set
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

/-- Ordered accepted labels. Each active row contributes the parity
of the remaining suffix. -/
def tails (m : Finset I → ℂ) : List I → ℂ
  | [] => 0
  | _ :: t => m t.toFinset + tails m t

/-- The evaluator on active labels L in order, with ambient set W.
A rejected label contributes the parity of L with that label inserted. -/
def expression (W : Finset I) (m : Finset I → ℂ) (L : List I) : ℂ :=
  tails m L + ∑ i ∈ W \ L.toFinset, m (insert i L.toFinset)

def Samples (W : Finset I) (m : Finset I → ℂ) : Prop :=
  ∀ L : List I, L.Nodup → L.toFinset ⊆ W → expression W m L = 0

theorem constant_above (W : Finset I) (m : Finset I → ℂ) (h : Samples W m)
    {A : Finset I} (hA : A ⊆ W) : m A = m W := by
  suffices ∀ n, ∀ U : Finset I, U ⊆ W → (W \ U).card = n → m U = m W from
    this _ A hA rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hU hn
    by_cases hw : W ⊆ U
    · rw [Subset.antisymm hU hw]
    have hw' : (W \ U).Nonempty := sdiff_nonempty.mpr hw
    have up (i : I) (hi : i ∈ W \ U) : m (insert i U) = m W := by
      refine ih _ ?_ _ (insert_subset (mem_sdiff.mp hi).1 hU) rfl
      rw [← hn,sdiff_insert]
      exact card_erase_lt_of_mem hi
    obtain ⟨i,hi⟩ := hw'
    have H := mem_sdiff.mp hi
    have huu := insert_subset H.1 hU
    have down (j : I) (hj : j ∈ W \ insert i U) : m (insert j (insert i U)) = m W := by
      refine ih _ ?_ _ (insert_subset (mem_sdiff.mp hj).1 huu) rfl
      rw [← hn,sdiff_insert,sdiff_insert]
      exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem hi)
    have h₁ := h U.toList U.nodup_toList (by simpa)
    have h₂ := h (i :: U.toList) (List.nodup_cons.mpr ⟨by simpa using H.2,U.nodup_toList⟩)
      (by simpa using huu)
    simp only [expression,tails,List.toFinset_cons,toList_toFinset] at h₁ h₂
    rw [sum_congr rfl up,sum_const,nsmul_eq_mul,hn] at h₁
    rw [sum_congr rfl down,sum_const,nsmul_eq_mul,sdiff_insert,card_erase_of_mem hi,hn,
        Nat.cast_sub (by rw [← hn]; exact card_pos.mpr ⟨i,hi⟩)] at h₂
    push_cast at h₂
    linear_combination h₂ - h₁
end QGCT.Quadrature
