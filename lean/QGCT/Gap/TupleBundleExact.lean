module

public import QGCT.Gap.TupleBundleCost

/-!
# Exact loss from bundling the columns

The ordinary, submodular and finite-batch prices have the
same shifts. Replacing d columns by k guarded occurrences
increases the direct decoder's loss by exactly k−d. Neither
the additive savings of the simultaneous pool nor those of
the readout change at any batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


variable {ρ : Fin d → Fin k} {X : BitString (n+k+(k+1))}

theorem read_shift (hv : ∀ i, ¬ Static (v i)) (hπ : Function.Surjective π) :
    Cut.Shift {mux v} {mux (guard v π)} (2*k-d) := by
  obtain ⟨ρ,hρ⟩ := hπ.hasRightInverse
  apply Cut.extension (φ:=read n π) (c:=0) (project_simple n π ρ) _
    (paid_read hv hρ)
  · rw [Set.image_singleton,factor]
    exact .refl _
  · rw [add_zero]
    exact project_cost n hπ
  rw [Cut.project_singleton (live_read v hρ)]
  apply Set.singleton_subset_iff.mpr
  rw [Set.mem_singleton_iff,← factor]
  exact funext fun x => congrArg (mux v) (restore n hρ x) |>.symm

def deficit (v : Fin d → BooleanFunction n) :=
  poolCost (Set.range v) + 2*d - poolCost {mux v}

def batchDeficit (v : Fin d → BooleanFunction n) (N : ℕ) :=
  batchCost (Set.range v) N + N*(2*d) - batchCost {mux v} N

theorem batch_loss (hv : ∀ i, ¬ Static (v i)) (hπ : Function.Surjective π) (N : ℕ) :
    batchDeficit (guard v π) N = batchDeficit v N + N*(k-d) := by
  have h := Indicator.batch (v:=v) Set.Subset.rfl N
  have hle : d ≤ k := by simpa using Fintype.card_le_of_surjective π hπ
  have h₁ : N*(2*k-d) + N*d = N*(2*k) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have h₂ : N*(k-d) + N*d = N*k := by rw [← Nat.mul_add,Nat.sub_add_cancel hle]
  have h₃ : N*(2*d) = N*d + N*d := by ring
  unfold batchDeficit
  rw [(shift hv hπ).batch,(read_shift hv hπ).batch]
  omega

theorem loss (hv : ∀ i, ¬ Static (v i)) (hπ : Function.Surjective π) :
    deficit (guard v π) = deficit v + (k-d) := by
  simpa only [batchDeficit,deficit,batchCost_one,one_mul] using batch_loss hv hπ 1

def saving (S : Pool n) := (poolCost S : ℝ) - maximumPrice S

def batchSaving (S : Pool n) (N : ℕ) := N*poolCost S - batchCost S N

theorem unchanged {T : Pool m} (h : Cut.Shift S T k) :
    saving T = saving S ∧ ∀ N, batchSaving T N = batchSaving S N := by
  constructor
  · rw [saving,saving,h.ordinary,h.price,Nat.cast_add]
    ring
  intro N
  rw [batchSaving,batchSaving,h.ordinary,h.batch,Nat.mul_add]
  omega

theorem transfer (hv : ∀ i, ¬ Static (v i)) (hπ : Function.Surjective π) :
    saving (Set.range (guard v π)) = saving (Set.range v) ∧
    saving {mux (guard v π)} = saving {mux v} ∧
    ∀ N, batchSaving (Set.range (guard v π)) N = batchSaving (Set.range v) N ∧
      batchSaving {mux (guard v π)} N = batchSaving {mux v} N :=
  ⟨(unchanged (shift hv hπ)).1,(unchanged (read_shift hv hπ)).1,
    fun N => ⟨(unchanged (shift hv hπ)).2 N,(unchanged (read_shift hv hπ)).2 N⟩⟩

end Bundle

end QGCT.Gap.Tuple