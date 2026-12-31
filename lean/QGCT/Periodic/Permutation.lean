module

public import QGCT.Periodic.Multiplicity

/-!
# A sharp separation between permutation and general character dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Function

variable {A W : Type*} [Fintype A] [Fintype W] {x : A → ℕ} {L : ℕ}

theorem permutation_bound (σ : Equiv.Perm W)
    (hs : ∀ d : ℕ, 0 < d → d ≤ L → (fixedPoints ⇑(σ ^ d)).ncard = ∑ i, x i ^ d) :
    Fintype.card (Space x L) ≤ Fintype.card W := by
  have h (d : ℕ) (hd : 0 < d) (hl : d ≤ L) :
      (∑ k ∈ d.divisors, (points (rot x L) k : ℤ)) =
        ∑ k ∈ d.divisors, (points σ k : ℤ) := by
    rw [← Nat.cast_sum,← Nat.cast_sum,rotates_sum x L hd hl,point_sum _ hd,hs d hd hl]
  rw [← points_card]
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (point_bound σ L)
  exact Int.ofNat_injective (unique_short h (Nat.succ_pos i) (mem_range.mp hi))

theorem permutation_five (x : A → ℕ) :
    (Fintype.card (Space x 5) : ℤ) + 2 * totals x 1 = totals x 3 + totals x 4 + totals x 5 := by
  have h (d : ℕ) (hd : 0 < d) (hl : d ≤ 5) :
      (∑ i ∈ d.divisors, (points (rot x 5) i : ℤ)) = totals x d := by
    unfold totals
    rw [← Nat.cast_sum,← Nat.cast_sum,rotates_sum x 5 hd hl]
  rw [← points_card,Nat.cast_sum,← h 1 (by decide) (by decide),← h 3 (by decide) (by decide),
    ← h 4 (by decide) (by decide),← h 5 (by decide) (by decide),
    show Nat.divisors 1 = {1} by decide +kernel,
    show Nat.divisors 3 = {1,3} by decide +kernel,
    show Nat.divisors 4 = {1,2,4} by decide +kernel,
    show Nat.divisors 5 = {1,5} by decide +kernel]
  norm_num [sum_range_succ]
  ring

theorem saving (x : A → ℕ) :
    Fintype.card (Space x 5) = optimum x + ∑ i, triples (x i) := by
  have he : totals x 3 = totals x 1 + 3 * ((∑ i, triples (x i) : ℕ) : ℤ) := by
    unfold totals
    rw [Nat.cast_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_one]
    exact_mod_cast (counts (x i)).2.1.symm
  have h₁ := permutation_five x
  have h₂ := formula x
  omega

theorem strict_saving (hx : ∃ i, 1 < x i) :
    optimum x < Fintype.card (Space x 5) := by
  rw [saving]
  apply Nat.lt_add_of_pos_right
  obtain ⟨i,hi⟩ := hx
  have hlt : x i < x i ^ 3 := by
    simpa using pow_lt_pow_right₀ hi (by decide : 1 < 3)
  have ht := (counts (x i)).2.1
  exact lt_of_lt_of_le (show 0 < triples (x i) by omega)
    (single_le_sum (f := fun j => triples (x j)) (fun j _ => Nat.zero_le _) (mem_univ i))

theorem binary_permutation_size : Fintype.card (Space (fun _ : Unit => 2) 5) = 52 := by
  have h := permutation_five (fun _ : Unit => 2)
  norm_num [totals] at h
  omega

end QGCT.Periodic
