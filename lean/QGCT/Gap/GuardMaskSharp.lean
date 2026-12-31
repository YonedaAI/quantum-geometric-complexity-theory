module

public import QGCT.Gap.GuardMaskEstimates

/-!
# Sharpness of the expected-query bound on the finite promise

The promise is the common reference versus one unknown
exceptional address. One designated row per address
suffices. Mixing the full test with the two constant
answers realizes exactly the lower bound.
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


open QGCT.Gap.PairTests.Isolation.Xor (Observer expected yes)
variable {α Ω : Type} [Fintype Ω] {δ ε : ℝ}

theorem reference_row (a : BitString n) (m d : ℕ) :
    reference n m d (Xor.includeAll n m (d+1) a) = true := by
  rw [reference,Xor.easy,Xor.includeAll,maskParity_zeroPrefix]

theorem trial_row (a : BitString n) (m d : ℕ) :
    trial a m d (Xor.includeAll n m (d+1) a) = false := by
  have h := congrFun (Xor.hard_include (miss a) m (d+1)) a
  simpa [trial,miss] using h

def inspect (m d : ℕ) : List (BitString n) → Observer (size n m d) d Bool
  | [] => .result false
  | a :: s => .query (Xor.includeAll n m (d+1) a)
      (fun b => if b then inspect m d s else .result true)

theorem reference_run (m d : ℕ) (s : List (BitString n)) :
    (inspect m d s).run (reference n m d) = false ∧
    ((inspect m d s).trace (reference n m d)).card ≤ s.length := by
  induction s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons a s ih =>
    simp only [inspect,Observer.run,Observer.trace,reference_row,ite_true,
      ih.1,List.length_cons,true_and]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih.2 _)

theorem trial_run (a : BitString n) (m d : ℕ) (s : List (BitString n)) (ha : a ∈ s) :
    (inspect m d s).run (trial a m d) = true := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    rw [inspect,Observer.run]
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [trial_row]
      rfl
    split
    · exact ih ha
    rfl

def completeTest (n m d : ℕ) : Observer (size n m d) d Bool :=
  inspect m d (univ : Finset (BitString n)).toList

theorem run_true (a : BitString n) (m d : ℕ) :
    (completeTest n m d).run (trial a m d) = true :=
  trial_run _ _ _ _ (by simp)

theorem run_false (n m d : ℕ) : (completeTest n m d).run (reference n m d) = false :=
  (reference_run _ _ _).1

theorem exact_count (n m d : ℕ) :
    ((completeTest n m d).trace (reference n m d)).card = 2^n := by
  refine le_antisymm ?_ (deterministic _ (fun a => by rw [run_true,run_false]; decide))
  simpa [completeTest,BitString] using (reference_run m d
    (univ : Finset (BitString n)).toList).2

theorem sharp (n m d : ℕ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/2) :
    ∃ (w : Fin 3 → ℝ) (O : Fin 3 → Observer (size n m d) d Bool),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ yes w O (reference n m d) = δ ∧
      (∀ a : BitString n, yes w O (trial a m d) = 1-δ) ∧
      expected w O (reference n m d) = (2:ℝ)^n * (1-2*δ) := by
  let w : Fin 3 → ℝ := ![δ,δ,1-2*δ]
  let O : Fin 3 → Observer (size n m d) d Bool :=
    ![.result false,.result true,completeTest n m d]
  refine ⟨w,O,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [w] <;> linarith
  · simp [w,Fin.sum_univ_three]
    ring
  · simp [Xor.yes,w,O,Fin.sum_univ_three,Observer.run,run_false]
  · intro a
    simp [Xor.yes,w,O,Fin.sum_univ_three,Observer.run,run_true]
    ring
  simp [Xor.expected,w,O,Fin.sum_univ_three,Observer.trace,exact_count,mul_comm]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
