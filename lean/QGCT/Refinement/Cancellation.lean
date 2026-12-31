module

public import QGCT.Refinement.Balance

/-!
# At most half of the nontrivial tuples can cancel
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

variable {X Y : Type*} [Fintype X] (s : X → ℤ)
open Fintype (card_option card_fun)


theorem two_levels (T : Type*) [Fintype T] :
    freqSum s T (-1) + freqSum s T 1 ≤ Fintype.card X ^ Fintype.card T := by
  let A := univ.filter fun x : T → X => ∑ i, s (x i) = -1
  let B := univ.filter fun x : T → X => ∑ i, s (x i) = 1
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have hw := (mem_filter.mp hx).2
    have hu := (mem_filter.mp hy).2
    exact (by norm_num : (-1:ℤ) ≠ 1) (hw.symm.trans hu)
  change #A + #B ≤ _
  rw [← card_union_of_disjoint hd,← Fintype.card_fun]
  exact card_le_univ _

def Limited (T : Type*) [Fintype T] :=
  2 * freqSum s T 0 ≤ Fintype.card X ^ Fintype.card T + freq s 0 ^ Fintype.card T

theorem limited_step (hs : Three s) (T : Type*) [Fintype T] (h : Limited s T) :
    Limited s (Option T) := by
  have h₁ := balance s hs T 1
  simp only [pow_one,Nat.cast_one] at h₁
  have hr := (balance_ineq h₁).trans (Nat.mul_le_mul_left _ (two_levels s T))
  have hw := Nat.mul_le_mul_left (freq s 0) (show 2*freqSum s T 0 ≤ _ from h)
  unfold Limited
  rw [freqSum_option s hs,zero_sub,zero_add,Fintype.card_option,pow_succ,pow_succ]
  calc
    _ ≤ (freq s 1 + freq s (-1)) * Fintype.card X ^ Fintype.card T +
          freq s 0 * (Fintype.card X ^ Fintype.card T + freq s 0 ^ Fintype.card T) := by
        rw [mul_add, ← mul_assoc 2 (freq s 0), mul_comm 2 (freq s 0),mul_assoc (freq s 0)]
        exact Nat.add_le_add hr hw
    _ = (freq s 1 + freq s (-1) + freq s 0) * Fintype.card X ^ Fintype.card T +
          freq s 0 ^ Fintype.card T * freq s 0 := by ring
    _ = _ := by rw [freq_eq s hs, mul_comm (Fintype.card X)]

theorem cancellation (hs : Three s) (T : Type*) [Fintype T] :
    2 * freqSum s T 0 ≤ Fintype.card X ^ Fintype.card T + freq s 0 ^ Fintype.card T := by
  refine Fintype.induction_empty_option (P:=Limited s) ?_ ?_ (limited_step s hs) T
  · intro A B _ e h
    let _ := Fintype.ofEquiv B e.symm
    unfold Limited
    rw [← freqSum_rename s e,← Fintype.card_congr e]
    exact h
  · unfold Limited
    simp [freqSum_empty]

theorem visible (hs : Three s) (T : Type*) [Fintype T] :
    Fintype.card X ^ Fintype.card T ≤ freq s 0 ^ Fintype.card T +
      2 * #{x : T → X | ∑ i, s (x i) ≠ 0} := by
  have he := card_filter_add_card_filter_not (s:=univ)
    (fun x : T → X => ∑ i, s (x i) = 0)
  rw [card_univ,Fintype.card_fun] at he
  have hc := cancellation s hs T
  unfold freqSum at hc
  simp only [ne_eq]
  omega
end QGCT.Refinement
