module

public import QGCT.Gap.LocalLower

/-!
# Unrestricted parity certificates

All n edge directions are sensitive on every row. Thus for n ≥ 3
the binary charge alone is (3n−2)/2 gates per copy. The optimal
NOT-only charge is added independently, with its exact rounding
at each finite batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n : ℕ}

theorem parity_support (n : ℕ) : (support (parity n)).card = n := by
  have he : support (parity n) = univ :=
    eq_univ_of_forall fun i => mem_support.mpr (FourCube.parity_uses n i)
  rw [he,card_univ,Fintype.card_fin]

theorem parity_sensitivity (x : BitString n) : sensitivity x (parity n) = n := by
  have he : univ.filter (changes x (parity n)) = univ := by
    apply eq_univ_of_forall
    intro i
    apply mem_filter.mpr
    refine ⟨mem_univ i,?_⟩
    simp [changes,flipAt,parity_update_not]
  rw [sensitivity,he,card_univ,Fintype.card_fin]

theorem parity_bound (hn : 3 ≤ n) :
    (4*n + 8*(n-1))*2^n ≤ units {parity n} := by
  apply le_trans _ (units_lower (Set.mem_singleton (parity n)) (by rw [parity_support]; exact hn))
  simp only [parity_support,parity_sensitivity,sum_const,card_univ,smul_eq_mul,BitString,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem parity_batch (hn : 3 ≤ n) (N : ℕ) :
    N*(n-1) + N*n/2 + (N*level (n/2) + (N*excess (n/2)) ⌈/⌉ slots (n/2)) ≤
      batchCost {parity n} N := by
  rw [← inversion_exact (parity_decrease n)]
  apply batch_lower
  apply le_trans _ (Nat.mul_le_mul_left _ (parity_bound hn))
  rw [scale]
  have hh : 2*(N*n/2) ≤ N*n := by omega
  linarith only [Nat.mul_le_mul_right (2^n) hh]

theorem parity_price (hn : 3 ≤ n) :
    (n:ℝ) - 1 + (n:ℝ)/2 + (level (n/2) + (excess (n/2):ℝ)/slots (n/2)) ≤
      maximumPrice {parity n} := by
  apply le_trans _ (price_lower (parity_decrease n))
  apply add_le_add_left
  rw [le_div_iff₀ (by exact_mod_cast scale_pos n : (0:ℝ) < scale n),scale]
  apply le_trans _ (Nat.cast_le.mpr (parity_bound hn))
  push_cast [show 1 ≤ n by omega]
  apply le_of_eq
  ring

theorem inversion_at_one (f : BooleanFunction n) :
    inversionCost {f} 1 = Nat.clog 2 (decrease (panel {f}) + 1) := by
  have he : Voting.coordinates (single f) = {f} := by
    ext g
    simp [Voting.coordinates,single]
  apply eq_of_forall_ge_iff
  intro k
  have h := inversion_batch_iff (single f) Nat.one_pos k
  rw [one_mul,← decrease_coordinates,he] at h
  exact h

theorem parity_ordinary (hn : 3 ≤ n) :
    n-1 + n/2 + Nat.clog 2 (n/2+1) ≤ complexity interpretation (single (parity n)) := by
  have h := parity_batch hn 1
  rw [← inversion_exact (parity_decrease n),inversion_at_one,parity_decrease,
    singleton_cost_one,one_mul,one_mul] at h
  exact h

end QGCT.Gap.Slices.LocalCoverage
