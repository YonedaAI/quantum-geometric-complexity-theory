module

public import QGCT.Gap.LiftAbundance

/-!
# Simultaneous lower bounds with simplified thresholds

For k ≥ 48 the price alone certifies at least 2^floor(k/3)
gates per copy at every batch size. The independent one-copy
count gives the stronger floor(2^k/(8k)) threshold.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

variable {n k : ℕ} {f : BooleanFunction (n+1)}

theorem cube_estimate (hk : 48 ≤ k) : 128*(k+10) ≤ 2^(k/3) := by
  have h (q : ℕ) (hq : 16 ≤ q) : 128*(3*q+12) ≤ 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih => rw [pow_succ]; omega
  exact le_trans (by omega : 128*(k+10) ≤ 128*(3*(k/3)+12)) (h _ (by omega))

theorem width_exp (hk : 48 ≤ k) : 8*2^(k/3) ≤ Balance.width k := by
  apply Balance.width_iff.mpr
  calc
    _ = 2^(k/3)*2^(k/3)*(128*(k+10)) := by ring
    _ ≤ 2^(k/3)*2^(k/3)*2^(k/3) := Nat.mul_le_mul_left _ (cube_estimate hk)
    _ ≤ 2^k := by rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem gate_cut (hk : 48 ≤ k) :
    2^k/(8*k) + (10*k+15) ≤ 2^k/(4*k) := by
  have h := cube_estimate hk
  have hl : 10*k+15 ≤ 2^k/(8*k) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply le_trans (Nat.mul_le_mul (by omega : 10*k+15 ≤ 2^(k/3)) (by omega : 8*k ≤ 2^(k/3)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 2*(2^k/(8*k)) ≤ 2^k/(4*k) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact le_trans (le_of_eq (by ring)) (Nat.div_mul_le_self (2^k) (8*k))
  omega

theorem price_cut (hk : 48 ≤ k) {b z : ℕ}
    (h : Balance.width k * b ≤ 4*(z + (10*k+13)*b)) :
    2^(k/3)*b ≤ z := by
  have hl := cube_estimate hk
  have hh := Nat.mul_le_mul_right b (by omega : 10*k+13 ≤ 2^(k/3))
  have hu := (Nat.mul_le_mul_right b (width_exp hk)).trans h
  rw [mul_assoc] at hu
  omega

structure Lower (k : ℕ) (h : BooleanFunction n) : Prop where
  gate : 2^k/(8*k) < complexity interpretation (single h)
  price : (2:ℝ)^(k/3) ≤ maximumPrice {h}
  batch : ∀ N, N*2^(k/3) ≤ batchCost {h} N

theorem many_hard (hf : UsesEveryBit f) (hk : 48 ≤ k) :
    ∃ (q : SubmodPrice (width n k) (Balance.budget k)) (T : Finset (BooleanFunction (width n k))),
      2^(2^k-1) ≤ T.card ∧ ∀ h ∈ T, member f _ h ∧ Lower k h ∧
        2^(k/3)*Balance.budget k ≤ q.value {h} := by
  obtain ⟨q,T,ht,hu⟩ := abundance hf (by omega : 10 ≤ k)
  refine ⟨q,T,(population_lower (by omega)).trans ht,?_⟩
  intro h hh
  obtain ⟨hm,hg,hp⟩ := hu h hh
  have hq := price_cut hk hp
  have hb := Balance.budget_pos k
  refine ⟨hm,⟨?_,?_,?_⟩,hq⟩
  · have := gate_cut hk
    omega
  · apply le_trans _ (price_le_maximum q hb {h})
    rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < Balance.budget k)]
    exact_mod_cast hq
  intro N
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left N hq).trans (price_le_batch q hb {h} N)


end QGCT.Gap.Slices.Lift
