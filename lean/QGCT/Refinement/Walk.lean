module

public import QGCT.Refinement.Progress

/-!
# Finite walks with unequal numbers of positive and negative symbols
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

variable {X Y : Type*} [Fintype X] (s : X → ℤ)
open Fintype (card_option card_fun)


def Three := ∀ x, s x = 1 ∨ s x = -1 ∨ s x = 0
def freq (v : ℤ) := #{x | s x = v}

def freqSum (T : Type*) [Fintype T] (v : ℤ) :=
  #{x : T → X | ∑ i, s (x i) = v}

theorem freq_wt (hs : Three s) (w : ℤ → ℕ) :
    (∑ x, w (s x)) = freq s 1 * w 1 + freq s (-1) * w (-1) + freq s 0 * w 0 := by
  have e (v : ℤ) : freq s v * w v = ∑ x, if s x = v then w v else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, freq]
  rw [e,e,e,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases hs x with h|h|h <;> norm_num [h]

theorem freq_eq (hs : Three s) :
    freq s 1 + freq s (-1) + freq s 0 = Fintype.card X := by
  simpa using (freq_wt s hs (fun _ => 1)).symm

theorem freqSum_rename {T U : Type*} [Fintype T] [Fintype U] (e : T ≃ U) (v : ℤ) :
    freqSum s T v = freqSum s U v := by
  unfold freqSum
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl X)) ?_
  intro x
  change (∑ i, s (x i)) = v ↔ (∑ j, s (x (e.symm j))) = v
  rw [Equiv.sum_comp e.symm (fun i => s (x i))]

theorem freqSum_empty {T : Type*} [Fintype T] [IsEmpty T] (v : ℤ) :
    freqSum s T v = if 0=v then 1 else 0 := by
  by_cases h : 0=v <;> simp [freqSum,h]

lemma freqSum_sum (U : Type*) [Fintype U] (t : ℤ) :
      freqSum s U t = ∑ x : U → X, if ∑ i, s (x i) = t then (1:ℕ) else 0 := by
    simp [freqSum]

theorem freqSum_step (T : Type*) [Fintype T] (v : ℤ) :
    freqSum s (Option T) v = ∑ x, freqSum s T (v - s x) := by
  let _ : DecidableEq (Option T) := Classical.typeDecidableEq _
  simp_rw [freqSum_sum]
  rw [← Fintype.sum_prod_type' (fun (x : X) (y : T → X) =>
    if ∑ i, s (y i) = v - s x then (1:ℕ) else 0)]
  apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β:=fun _ => X))
  intro x
  rw [Fintype.sum_option]
  change (if s (x none) + ∑ i, s (x (some i)) = v then (1:ℕ) else 0) =
    if ∑ i, s (x (some i)) = v - s (x none) then 1 else 0
  simp only [eq_sub_iff_add_eq,add_comm]

theorem freqSum_option (hs : Three s) (T : Type*) [Fintype T] (v : ℤ) :
    freqSum s (Option T) v =
      freq s 1 * freqSum s T (v-1) + freq s (-1) * freqSum s T (v+1) +
      freq s 0 * freqSum s T v := by
  rw [freqSum_step]
  simpa using freq_wt s hs (fun t => freqSum s T (v-t))
end QGCT.Refinement
