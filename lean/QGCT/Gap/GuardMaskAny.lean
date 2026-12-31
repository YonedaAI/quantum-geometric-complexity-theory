module

public import QGCT.Gap.GuardMaskRelativePhase

/-!
# Local perturbations around an arbitrary old table

After adding r address bits and m seven-bit blocks,
the original table and the exceptional family stay
within four gates of the direct upper comparison. The
gap grows by at least m/2 minus five.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def near (h : Wire n) (a : BitString r) (m : ℕ) :=
  changeTable h (chain (miss a) m)

def center (h : Wire n) (r m : ℕ) := baseTable h (r+7*m)

variable {a : BitString r}

theorem near_cost (hh : ¬Static h) (hr : 0 < r) (a : BitString r) (m : ℕ) :
    poolCost {center h r m} + r + 11*m ≤ poolCost {near h a m} + 1 ∧
    poolCost {near h a m} ≤ poolCost {center h r m} + r + 11*m + 4 := by
  have hl := table_cost hh (one_row a) m
  rw [miss_support] at hl
  have hc := complement_cost h (r+7*m)
  have hu := (prices_above h (chain (miss a) m) 1).1
  rw [batchCost_one,batchCost_one,batchCost_one,chain_pool (miss_live hr _)] at hu
  have := miss_cost hr a
  unfold center near
  omega

theorem near_batch (hh : ¬Static h) (hr : 0 < r) (a : BitString r) (m N : ℕ) :
    batchCost {center h r m} N + N*(r+7*m) ≤ batchCost {near h a m} N ∧
    batchCost {near h a m} N + m*(N/2) ≤
      batchCost {center h r m} N + N*(r+11*m+4) := by
  obtain ⟨s,hs⟩ := nonstatic_values (chain_nonstatic (miss_live hr a) m) true
  have hl := (prices_below hh hs N).1
  have hx := chain_support (one_row a) m
  rw [miss_support] at hx
  refine ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left N hx) _).trans hl,?_⟩
  have hu := (prices_above h (chain (miss a) m) N).1
  have := chain_batch (miss a) m N
  have := (batchCost_upper _ N).trans (Nat.mul_le_mul_left _ (miss_cost hr a))
  unfold center near
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem near_price (hh : ¬Static h) (hr : 0 < r) (a : BitString r) (m : ℕ) :
    maximumPrice {center h r m} + r + 7*m ≤ maximumPrice {near h a m} ∧
    maximumPrice {near h a m} ≤ maximumPrice {center h r m} + r + 21*m/2 + 4 := by
  obtain ⟨s,hs⟩ := nonstatic_values (chain_nonstatic (miss_live hr a) m) true
  have hl := (prices_below hh hs 1).2
  have hx := chain_support (one_row a) m
  rw [miss_support] at hx
  have hx' : (r:ℝ) + 7*m ≤ (Support.support (chain (miss a) m)).card := by exact_mod_cast hx
  have hu := (prices_above h (chain (miss a) m) 1).2
  have hv : maximumPrice {miss a} ≤ r :=
    (Voting.maximum_cost _).trans (by exact_mod_cast miss_cost hr a)
  unfold center near
  constructor
  · linarith only [hx',hl]
  linarith only [hu,hv,chain_price (miss a) m]

theorem near_gap (hh : ¬Static h) (hr : 0 < r) (a : BitString r) (m : ℕ) :
    Xor.saving (center h r m) + m/2 ≤ Xor.saving (near h a m) + 5 := by
  have hl : (poolCost {center h r m}:ℝ) + r + 11*m ≤ poolCost {near h a m} + (1:ℝ) := by
    exact_mod_cast (near_cost hh hr a m).1
  unfold Xor.saving
  linarith only [hl,(near_price hh hr a m).2]

theorem near_savings (hh : ¬Static h) (hr : 0 < r) (a : BitString r) (m N : ℕ) :
    batchCost {near h a m} N + N*poolCost {center h r m} + m*(N/2) ≤
      N*poolCost {near h a m} + batchCost {center h r m} N + N*5 := by
  have hl := Nat.mul_le_mul_left N (near_cost hh hr a m).1
  have hu := (near_batch hh hr a m N).2
  simp only [Nat.mul_add,Nat.mul_one] at hl hu
  omega

theorem near_outside {s : BitString (n+(r+7*m))}
    (ha : Xor.old r m (rear s) ≠ a) :
    near h a m s = center h r m s := by
  have he : miss a (Xor.old r m (rear s)) = true := by simp [miss,ha]
  have hh := Xor.accept m _ he
  simp [near,changeTable,hh,center,baseTable]

theorem near_profile (hh : Resilient d h) (a : BitString r) (m : ℕ) :
    Xor.Profiled d (near h a m) (center h r m) := profile hh _

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
