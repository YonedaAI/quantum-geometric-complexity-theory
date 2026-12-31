module

public import QGCT.Catalog.SATCount
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summing the information requirements over all cuts

Among 2^d diagonal tests it is enough to distinguish any 2^h of them.
The missing d−h bits only remove the bottom levels of the sum. The
cost of the remaining cuts is quadratic in h.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Finset

variable {h T : ℕ}

theorem sum_drop (hh : h ≤ d) :
    (∑ i ∈ range d, (i - (d-h))) = ∑ i ∈ range h, i := by
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hh]
  rw [sum_range_add]
  have hz : (∑ i ∈ range (d-h), (i - (d-h))) = 0 := by
    apply sum_eq_zero
    exact fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
  simp [hz]

theorem weight (hh : h ≤ d) :
    ∑ a : Position d, (h - (d-level a) - 1) = 8 * (h * (h-1)) := by
  have he (a : Position d) : h - (d-level a) - 1 = a.1.val - (d-h) := by
    unfold level
    have := a.1.isLt
    omega
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i - (d-h)),sum_drop hh,← sum_range_id_mul_two]
  ring

variable {α β : Type*} [Fintype β] [Fintype α] {index : α → Name d}
  {w : Position d → α → List β}

theorem aggregate (hh : h ≤ d) (hs : 2^h ≤ Fintype.card α)
    (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : ∀ a, Function.Injective fun i => (side a (index i),w a i)) :
    Fintype.card α * (8 * (h * (h-1))) ≤
      b * ∑ i, ∑ a : Position d, (w a i).length := by
  rw [← weight hh,mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  simpa only [card_univ] using total_length (h := h) (S := univ) (w := w a)
    (u := fun i => side a (index i)) hb hb' (Set.injOn_of_injective (hi a))
    (by simpa only [card_univ] using hs)

theorem area (hh : h ≤ d) (hs : 2^h ≤ Fintype.card α)
    (hb : Fintype.card β < 2^b) (hb' : 0 < b)
    (hi : ∀ a, Function.Injective fun i => (side a (index i),w a i))
    (ht : ∀ i, ∑ a : Position d, (w a i).length ≤ T) :
    8 * (h * (h-1)) ≤ b*T := by
  apply Nat.le_of_mul_le_mul_left _ (lt_of_lt_of_le (Nat.two_pow_pos _) hs)
  refine (aggregate hh hs hb hb' hi).trans ?_
  calc
    _ ≤ b * ∑ _ : α, T := Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => ht i))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring

end QGCT.Catalog.Split
