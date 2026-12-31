module

public import QGCT.Gap.MaskCompletion

/-!
# Keeping the old task under a fixed restriction

All the fresh bits can be pinned to a single shared zero
gate. At arbitrary query rows it suffices to force the old
task true at their projections to the old inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def old (n : ℕ) : (m : ℕ) → BitString (n+7*m) → BitString n
  | 0, x => x
  | m+1, x => old n m (right (next (n+7*m)) x)

def includeOld (n : ℕ) : (m : ℕ) → BitString n → BitString (n+7*m)
  | 0, x => x
  | m+1, x => install (next (n+7*m)) (ground 7) (includeOld n m x)

theorem chain_include (f : Wire n) (m : ℕ) (x : BitString n) :
    chain f m (includeOld n m x) = f x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,includeOld,joined_eq,show seven (ground 7) = false by decide,Bool.false_or,ih]

theorem accept (m : ℕ) (x : BitString (n+7*m)) (h : f (old n m x) = true) :
    chain f m x = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [chain,joined]
    simp [ih _ h]

theorem mask_agrees (m : ℕ) (x : BitString (n+m)) {g : Wire n}
    (h : f (suffix n m x) = g (suffix n m x)) : maskParity f m x = maskParity g m x := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [maskParity_step,maskParity_step,balancedLift,balancedLift]
    exact congrArg (fun b => x 0 ^^ b) (ih _ h)

def projectOld (n m r : ℕ) := old n m ∘ suffix (n+7*m) r

theorem agrees {x : BitString (n+7*m+r)} (h : f (projectOld n m r x) = true) :
    hard f m r x = easy n m r x := mask_agrees r x (accept m _ h)

def includeAll (n m r : ℕ) (x : BitString n) := zeroPrefix (includeOld n m x) r

theorem hard_include (f : Wire n) (m r : ℕ) :
    hard f m r ∘ includeAll n m r = f := by
  funext x
  rw [hard,Function.comp_apply,includeAll,maskParity_zeroPrefix,chain_include]

theorem old_wire (n m : ℕ) (i : Fin (n+7*m)) :
    (fun x => includeOld n m x i) ∈ inputs n ∪ ({fun _ => false} : Pool n) := by
  induction m with
  | zero => exact Or.inl ⟨i,rfl⟩
  | succ m ih =>
    obtain ⟨j,rfl⟩ := (next (n+7*m)).surjective i
    cases j with
    | inl j => exact Or.inr (funext fun x => by simp [includeOld,ground])
    | inr j => simpa only [includeOld,install_right] using ih j

theorem include_wire (n m r : ℕ) (i : Fin (n+7*m+r)) :
    (fun x => includeAll n m r x i) ∈ inputs n ∪ ({fun _ => false} : Pool n) := by
  induction r with
  | zero => exact old_wire n m i
  | succ r ih =>
    cases i using Fin.cases with
    | zero => exact Or.inr rfl
    | succ j => simpa only [includeAll,zeroPrefix,Fin.cons_succ] using ih j

theorem include_coordinates (n m r : ℕ) :
    Voting.coordinates (includeAll n m r) ⊆ inputs n ∪ ({fun _ => false} : Pool n) := by
  rintro _ ⟨i,rfl⟩
  exact include_wire _ _ _ _

theorem lower_price (f : Wire n) (m r : ℕ) :
    maximumPrice {f} ≤ maximumPrice {hard f m r} + 1 := by
  have h := Voting.maximum_singleton (includeAll n m r) (hard f m r)
  rw [hard_include] at h
  have h₁ := (price_relative (include_coordinates n m r)).trans (Voting.maximum_cost _)
  have h₂ : poolCost {(fun _ : BitString n => false)} ≤ 1 := by
    rw [Slices.Lift.cost_single]
    exact (Synthesis.const false).complexity_le
  have h₃ : (poolCost {(fun _ : BitString n => false)}:ℝ) ≤ 1 := by exact_mod_cast h₂
  linarith only [h,h₁,h₃]

theorem lower_batch (f : Wire n) (m r N : ℕ) :
    batchCost {f} N ≤ batchCost {hard f m r} N + N := by
  have h := Voting.batch_singleton (includeAll n m r) (hard f m r) N
  rw [hard_include] at h
  have h₁ := (Slices.Lift.batch_relative (include_coordinates n m r) N).trans (batchCost_upper _ _)
  have h₂ : poolCost {(fun _ : BitString n => false)} ≤ 1 := by
    rw [Slices.Lift.cost_single]
    exact (Synthesis.const false).complexity_le
  have := h₁.trans (Nat.mul_le_mul_left N h₂)
  omega

end QGCT.Gap.PairTests.Isolation.Xor
