module

public import QGCT.Gap.MaskCosts
public import QGCT.Gap.BranchParity

/-!
# Batch and price bounds for all parity masks

Charge only the actual batch cost of parity on the m new
inputs and one old signal. This preserves any batch savings
of that parity computation.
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

open Slices

def extension (f : Wire n) : (m : ℕ) → BitString (n+m) → BitString (m+1)
  | 0, x => fun _ => f x
  | m+1, x => Fin.cons (x 0) (extension f m (Fin.tail x))

def suffix (n : ℕ) : (m : ℕ) → BitString (n+m) → BitString n
  | 0, x => x
  | m+1, x => suffix n m (Fin.tail x)

theorem parity_cons (c : Bool) (x : BitString n) :
    parity (n+1) (Fin.cons c x) = (c ^^ parity n x) := by
  cases c with
  | false => exact (congrFun (Branch.parity_zero n) x).trans (by simp)
  | true => exact (congrFun (Branch.parity_one n) x).trans (by simp)

theorem parity_extension (f : Wire n) (m : ℕ) :
    parity (m+1) ∘ extension f m = maskParity f m := by
  induction m with
  | zero =>
    funext x
    simp [extension,maskParity,parity,parityOn_eq_sum]
  | succ m ih =>
    funext x
    rw [Function.comp_apply,extension,parity_cons]
    exact congrArg (fun b => x 0 ^^ b) (congrFun ih (Fin.tail x))

theorem extension_coords (f : Wire n) (m : ℕ) :
    Voting.coordinates (extension f m) ⊆ inputs (n+m) ∪ {f ∘ suffix n m} := by
  induction m with
  | zero =>
    rintro _ ⟨i,rfl⟩
    exact Or.inr rfl
  | succ m ih =>
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨0,rfl⟩
    | succ i =>
      rcases ih (show (fun x => extension f m x i) ∈ Voting.coordinates (extension f m)
          from ⟨i,rfl⟩) with ⟨j,hj⟩|h
      · exact Or.inl ⟨j.succ,funext fun x => by
          simp only [extension,Fin.cons_succ]
          exact congrFun hj (Fin.tail x)⟩
      exact Or.inr (funext fun x => by
        simpa [extension,suffix] using congrFun (Set.mem_singleton_iff.mp h) (Fin.tail x))

theorem suffix_coords (n m : ℕ) : Voting.coordinates (suffix n m) ⊆ inputs (n+m) := by
  induction m with
  | zero => rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩
  | succ m ih =>
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := ih (show (fun x => suffix n m x i) ∈ Voting.coordinates (suffix n m)
      from ⟨i,rfl⟩)
    exact ⟨j.succ,funext fun x => congrFun hj (Fin.tail x)⟩

theorem batch (f : Wire n) (m N : ℕ) :
    batchCost {maskParity f m} N ≤ batchCost {f} N + batchCost {parity (m+1)} N := by
  rw [← parity_extension]
  apply (Voting.batch_singleton _ _ _).trans
  apply Nat.add_le_add_right
  exact (Lift.batch_relative (extension_coords f m) N).trans
    (Lift.batch_project _ (suffix_coords _ _) _ _)

theorem price_relative {S T : Pool n} (h : T ⊆ inputs n ∪ S) :
    maximumPrice T ≤ maximumPrice S := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained T
  rw [← hp]
  apply le_trans _ (price_le_maximum p hb S)
  have hh := (p.mono h).trans (Voting.price_union p _ _)
  rw [p.free,zero_add] at hh
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg b)

theorem price (f : Wire n) (m : ℕ) :
    maximumPrice {maskParity f m} ≤ maximumPrice {f} + maximumPrice {parity (m+1)} := by
  rw [← parity_extension]
  apply (Voting.maximum_singleton _ _).trans
  apply add_le_add_left
  apply (price_relative (extension_coords _ _)).trans
  apply (Voting.maximum_singleton _ _).trans
  have h := Voting.maximum_cost (Voting.coordinates (suffix n m))
  rw [← batchCost_one,Lift.batch_inputs (suffix_coords _ _)] at h
  simpa using add_le_add_left h (maximumPrice {f})

theorem batch_upper (f : Wire n) (m N : ℕ) :
    batchCost {maskParity f m} N ≤ batchCost {f} N + N*(4*m) := by
  apply (batch f m N).trans
  apply Nat.add_le_add_left
  apply (batchCost_upper _ _).trans
  simp [Lift.cost_single,Full.parity_exact (Nat.succ_pos m)]

theorem price_upper (f : Wire n) (m : ℕ) :
    maximumPrice {maskParity f m} ≤ maximumPrice {f} + 4*m := by
  apply (price f m).trans
  apply add_le_add_right
  apply (Voting.maximum_complexity _).trans
  simp [Full.parity_exact (Nat.succ_pos m)]

end QGCT.Gap.PairTests.Isolation.Xor
