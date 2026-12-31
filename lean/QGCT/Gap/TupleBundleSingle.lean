module

public import QGCT.Gap.TupleBundleExact

/-!
# One common data function

With a single old column, the direct readout's exact loss
is k−1. This holds independently of the complexity, price
or optimal batch size of the old function.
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


namespace Single

open Probe

variable {f : BooleanFunction n}
  {U : Pool (n+k+(k+1))} {I : Finset (Fin k)} {g : ℕ}


def common (f : BooleanFunction n) : Fin 1 → BooleanFunction n := fun _ => f

def one (k : ℕ) : Fin k → Fin 1 := fun _ => 0

def fan (f : BooleanFunction n) (k : ℕ) := guard (common f) (one k)

theorem onto (hk : 0 < k) : Function.Surjective (one k) :=
  fun _ => ⟨⟨0,hk⟩,Subsingleton.elim _ _⟩

theorem common_nonconstant (hf : ¬ Static f) : ∀ i, ¬ Static (common f i) := fun _ => hf

theorem single_range (f : BooleanFunction n) : Set.range (common f) = {f} := by
  ext x
  exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨0,(Set.mem_singleton_iff.mp h).symm⟩⟩

theorem direct (hf : ¬ Static f) (N : ℕ) :
    batchCost {mux (common f)} N = batchCost {f} N + N*2 := by
  apply le_antisymm (Indicator.batch (single_range f).subset N)
  exact (Indicator.selected_lower (common_nonconstant hf) 0).batch N

theorem span (hf : ¬ Static f) (hk : 0 < k) :
    Cut.Shift {f} (Set.range (fan f k)) k := by
  rw [← single_range f]
  exact shift (common_nonconstant hf) (onto hk)

theorem scalar (hf : ¬ Static f) (hk : 0 < k) (N : ℕ) :
    batchCost {mux (fan f k)} N = batchCost {f} N + N*(2*k+1) := by
  unfold fan
  rw [(read_shift (common_nonconstant hf) (onto hk)).batch,direct hf,Nat.add_assoc,← Nat.mul_add]
  congr 2
  omega

theorem cost (hf : ¬ Static f) (hk : 0 < k) :
    poolCost {mux (fan f k)} = poolCost {f} + 2*k+1 := by
  simpa only [batchCost_one,one_mul,add_assoc] using scalar hf hk 1

theorem price (hf : ¬ Static f) (hk : 0 < k) :
    maximumPrice {mux (fan f k)} = maximumPrice {f} + (2*k+1:ℕ) := by
  apply tendsto_nhds_unique (average_tendsto_price _)
  apply ((average_tendsto_price _).add
    (tendsto_const_nhds (x := ((2*k+1:ℕ):ℝ)))).congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  simp only [scalar hf hk,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_left₀ _ (show (N:ℝ) ≠ 0 by positivity)]

theorem lost (hf : ¬ Static f) (hk : 0 < k) :
    deficit (fan f k) = k - 1 := by
  rw [deficit,(span hf hk).ordinary,cost hf hk]
  omega

theorem exact (hf : ¬ Static f) (hk : 0 < k) :
    IsLeast {g | Clean {mux (fan f k)} g} (poolCost {f} + 3*k) := by
  have hh := clean_optimal (nonconstant (common_nonconstant hf) (one k))
  change IsLeast _ (poolCost (Set.range (fan f k)) + 2*k) at hh
  rwa [(span hf hk).ordinary,show poolCost {f}+k+2*k = poolCost {f}+3*k by omega] at hh

end Single

end Bundle

end QGCT.Gap.Tuple