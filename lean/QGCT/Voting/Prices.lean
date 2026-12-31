module

public import QGCT.Voting.Substitution
public import QGCT.Masking.Translation

/-!
# Optimal submodular prices of shifted hypotheses and majority votes

One substitution supplies all votes to a majority circuit simultaneously.
The numerical price bounds use the optimal submodular price, including
when the different votes attain their optima at different prices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Voting

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n L b : ℕ}

theorem projection_majority (L : ℕ) :
    complexity interpretation (single (majority (n := L) (fun i : Fin L => fun x => x i))) ≤
      9 * (L - 1) + 1 :=
  (majority_synthesis (S := inputs L) (fun i : Fin L => fun x => x i)
    (fun i => ⟨i, rfl⟩)).complexity_le

/-- An individual price bound, in integer units. -/
theorem majority_units (p : SubmodPrice n b) (v : Fin L → BooleanFunction n) :
    p.value {majority v} ≤ (∑ i, p.value {v i}) + (9*(L-1)+1)*b := by
  let φ := fun (x : BitString n) (i : Fin L) => v i x
  let f := majority (n := L) (fun i : Fin L => fun x => x i)
  apply (pullback_singleton p φ f).trans
  exact Nat.add_le_add (price_range p v)
    (((pullback p φ).circuit_bound f).trans (Nat.mul_le_mul_right b (projection_majority L)))

theorem majority_units_le (p : SubmodPrice n b) (v : Fin L → BooleanFunction n)
    {s : ℕ} (h : ∀ i, p.value {v i} ≤ s) :
    p.value {majority v} ≤ L*s + (9*(L-1)+1)*b := by
  apply (majority_units p v).trans
  apply Nat.add_le_add_right
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

/-- Exact shared-gate overhead above the sum of optimal input scores. -/
theorem majority_price (v : Fin L → BooleanFunction n) :
    Batch.maximumPrice {majority v} ≤
      (∑ i, Batch.maximumPrice {v i}) + (9*(L-1)+1 : ℕ) := by
  let φ := fun (x : BitString n) (i : Fin L) => v i x
  let f := majority (n := L) (fun i : Fin L => fun x => x i)
  apply (maximum_singleton φ f).trans
  exact add_le_add (maximum_range v)
    ((maximum_complexity f).trans (Nat.cast_le.mpr (projection_majority L)))

theorem majority_price_le (v : Fin L → BooleanFunction n) {s : ℝ}
    (h : ∀ i, Batch.maximumPrice {v i} ≤ s) :
    Batch.maximumPrice {majority v} ≤ L*s + (9*(L-1)+1 : ℕ) := by
  apply (majority_price v).trans
  apply add_le_add_left
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem complement_units (p : SubmodPrice n b) (g : BooleanFunction n) (a : Bool) :
    p.value {fun x => g x ^^ a} ≤ p.value {g} + b := by
  cases a with
  | false => simp
  | true =>
    simp only [Bool.xor_true]
    have h := p.step {g} .not (fun _ => g) (fun _ => rfl)
    exact (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans h

theorem complement_price (g : BooleanFunction n) (a : Bool) :
    Batch.maximumPrice {fun x => g x ^^ a} ≤ Batch.maximumPrice {g} + 1 := by
  obtain ⟨b, hb, p, hp⟩ := Batch.maximumPrice_attained {fun x => g x ^^ a}
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [← hp]
  apply le_trans _ (add_le_add_left (Batch.price_le_maximum p hb {g}) 1)
  rw [← div_self hb'.ne', ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast complement_units p g a) hb'.le

theorem shift_coordinate (a : BitString n) (i : Fin n) :
    complexity interpretation (single (fun x => Masking.shift a x i)) ≤ 1 := by
  have hp : Synthesis interpretation (inputs n) {fun x => x i} 0 := Synthesis.of_mem ⟨i, rfl⟩
  cases h : a i with
  | false => simpa [Masking.shift, h] using hp.complexity_le.trans (Nat.zero_le 1)
  | true => simpa [Masking.shift, h] using hp.not.complexity_le

theorem shift_coordinates (a : BitString n) :
    poolCost (coordinates (Masking.shift a)) ≤ n := by
  apply (range_cost (fun i x => Masking.shift a x i)).trans
  simpa using sum_le_sum (s := univ) (fun i _ => shift_coordinate a i)

theorem shifted_price (g : BooleanFunction n) (a : BitString n) (b : Bool) :
    Batch.maximumPrice {fun x => g (Masking.shift a x) ^^ b} ≤
      Batch.maximumPrice {g} + n + 1 := by
  apply (complement_price (g ∘ Masking.shift a) b).trans
  apply add_le_add_left
  rw [add_comm (Batch.maximumPrice {g})]
  exact (maximum_singleton (Masking.shift a) g).trans
    (add_le_add_left ((maximum_cost _).trans (Nat.cast_le.mpr (shift_coordinates a))) _)

end QGCT.Voting
