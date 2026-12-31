module

public import QGCT.Gap.TupleSquareScale

/-!
# Removing the mandatory count from all costs

The restrictions also cover a constant old predicate.
The remaining work of a four-way split lies between the
scalar work minus two and the scalar work plus 3t².
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


theorem minimum (f : BooleanFunction n) (hk : 2 ≤ k) (N : ℕ) :
    batchCost {f} N + N*2^k ≤ batchCost (cells f k) N + N*2 := by
  by_cases hf : Static f
  · obtain ⟨b,rfl⟩ := hf
    have hu := batchCost_upper ({fun _ : BitString n => b} : Pool n) N
    have hc := Nat.mul_le_mul_left N (cost_from_inputs (n:=n) (Synthesis.const b))
    have hm := Terminal.base_price (paid (fun _ : BitString n => b) hk)
    rw [size] at hm
    obtain ⟨a,ha,p,hp⟩ := maximumPrice_attained (cells (fun _ : BitString n => b) k)
    rw [← hp,le_div_iff₀ (by positivity : (0:ℝ) < a)] at hm
    have h₁ : 2^k * a ≤ p.value (cells (fun _ : BitString n => b) k) := by exact_mod_cast hm
    have h₂ := (Nat.mul_le_mul_left N h₁).trans (price_le_batch _ ha _ N)
    rw [← mul_assoc] at h₂
    have h₃ := Nat.le_of_mul_le_mul_right h₂ ha
    exact (Nat.add_le_add (hu.trans hc) h₃).trans (by omega)
  have hi := lower hf hk N
  have hh : 2 ≤ 2^k := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [← Nat.sub_add_cancel hh, mul_add, ← add_assoc]
  exact Nat.add_le_add_right hi _

theorem cost_min (f : BooleanFunction n) (hd : 5 ≤ d) :
    poolCost {f} + area d ≤ poolCost (cells f (4*d)) + 2 := by
  simpa only [batchCost_one,one_mul,area_eq] using minimum f (show 2 ≤ 4*d by omega) 1

theorem price_min (f : BooleanFunction n) (hd : 5 ≤ d) :
    maximumPrice {f} + area d ≤ maximumPrice (cells f (4*d)) + 2 := by
  by_cases hf : Static f
  · obtain ⟨b,rfl⟩ := hf
    have hc : poolCost ({fun _ : BitString n => b} : Pool n) ≤ 1 :=
      cost_from_inputs (Synthesis.const b)
    have hu := (Voting.maximum_cost _).trans (Nat.cast_le.mpr hc)
    have hm := Terminal.base_price (paid (fun _ : BitString n => b) (show 2 ≤ 4*d by omega))
    rw [size,← area_eq] at hm
    norm_num at hu
    linarith
  have hm := price_lower hf (show 2 ≤ 4*d by omega)
  have hh : 2 ≤ 2^(4*d) :=
    (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.cast_sub hh,Nat.cast_ofNat,← area_eq] at hm
  linarith

end Excess

end Cells

end QGCT.Gap.Tuple