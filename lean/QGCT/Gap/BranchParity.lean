module

public import QGCT.Gap.BranchElimination

/-!
# Parity with repeated integer rounding

At each restriction to k remaining variables, both projected
targets are parities up to a free negation. Both tests hold on
every row. Rounding takes place at each restriction separately,
before the exact inversion cost is added.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N : ℕ}

@[simp] theorem side_single (a : Bool) (f : BooleanFunction (n+1)) :
    side a {f} = {cof a f} := Set.image_singleton

theorem weight_withBit (a : Bool) (x : BitString n) :
    BitString.weight (withBit a x) = BitString.weight x + a.toNat := by
  rw [BitString.weight_cons_succ]
  simp [withBit,Nat.add_comm]

@[simp] theorem parity_zero (n : ℕ) : cof false (parity (n+1)) = parity n := by
  funext x
  simp only [cof,Function.comp_apply,parity_eq_decide_weight,weight_withBit,Bool.toNat_false,
    Nat.add_zero]

@[simp] theorem parity_one (n : ℕ) :
    cof true (parity (n+1)) = fun x => !(parity n x) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [cof,parity_eq_decide_weight,weight_withBit]
  omega

theorem parity_strong (hn : 0 < n) (x : BitString n) :
    Strong x (parity (n+1)) := by
  refine ⟨by simp [Change],fun a => ?_⟩
  apply not_flat a (x := prefixOnes n 0) (y := prefixOnes n 1)
  cases a <;> simp [parity_eq_decide_weight,prefix_weight hn,prefix_weight (Nat.zero_le n)]

theorem parity_step (hn : 0 < n) (N : ℕ) :
    binCost {parity n} N + (3*fullDemand n N + 1)/2 ≤ binCost {parity (n+1)} N := by
  have hh := full_lower hn (S := {parity (n+1)}) (fun x =>
    ⟨_,Set.mem_singleton _,parity_strong hn x⟩) N
  rw [side_single,side_single,parity_zero,parity_one] at hh
  have := bin_neg_le (parity n) N
  omega

def paritySum (n N : ℕ) := ∑ k ∈ range (n-1), (3*fullDemand (k+1) N + 1)/2

theorem parity_sum (n N : ℕ) : paritySum n N ≤ binCost {parity n} N := by
  induction n with
  | zero => simp [paritySum]
  | succ n ih =>
    by_cases hn : 0 < n
    · apply le_trans _ (parity_step hn N)
      have hh : paritySum (n+1) N = paritySum n N + (3*fullDemand n N+1)/2 := by
        simpa only [paritySum,Nat.add_sub_cancel,Nat.sub_add_cancel hn] using
          sum_range_succ (fun k => (3 * fullDemand (k+1) N+1)/2) (n-1)
      rw [hh]
      exact Nat.add_le_add_right ih _
    simp [paritySum,show n = 0 by omega]

theorem parity_linear (n : ℕ) (hp : 0 < N) :
    (n-1)*((3*N+4)/2) ≤ binCost {parity n} N := by
  apply le_trans _ (parity_sum n N)
  unfold paritySum
  simpa using sum_le_sum (s := range (n-1))
    (f := fun _ => (3*N+4)/2) (g := fun k => (3*fullDemand (k+1) N + 1)/2)
    (fun k _ => by have := demand_strict (n := k+1) (Nat.succ_pos k) hp; omega)

theorem parity_batch (n N : ℕ) :
    paritySum n N + (N*level (n/2) + (N*excess (n/2)) ⌈/⌉ slots (n/2)) ≤
      batchCost {parity n} N := by
  rw [← inversion_exact (parity_decrease n)]
  exact (Nat.add_le_add_right (parity_sum n N) _).trans (combined _ _)

theorem parity_ordinary (n : ℕ) :
    3*(n-1) + Nat.clog 2 (n/2+1) ≤ complexity interpretation (single (parity n)) := by
  have h := (Nat.add_le_add_right (parity_linear n Nat.one_pos) _).trans
    (combined {parity n} 1)
  rw [LocalCoverage.inversion_at_one,parity_decrease,singleton_cost_one] at h
  omega

end QGCT.Gap.Slices.Branch
