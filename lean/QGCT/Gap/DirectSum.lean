module

public import QGCT.Gap.DirectInduction
public import QGCT.Gap.DirectPromise
public import QGCT.Gap.PairDouble

/-!
# An unbounded additive gap on single Boolean outputs

The disjunction of m independent copies has exactly
11m−1 gates, even if signs are free. Its two-pool
cost is at most 21m−2. Thus the gap to the largest
submodular price is at least half a gate per block,
uniformly at every positive number of blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {p : Program signature (m*7) k}

/-- Every normalized scheme pays 11m−1 binary gates,
independently of the layout and the row tests. -/
theorem direct_network {D : BitString n → Prop} {P : Scheme D}
    (e : Fin m × Vertex ≃ Fin n) (ht : P.Used (readout e)) :
    11*m ≤ P.gates.card + 1 :=
  direct_of_promise promise_lower m e P ht

/-- Unrestricted shared programs, even with negations and constants free. -/
theorem direct_binary (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    11*m - 1 ≤ p.cost Cslib.Circuits.Boolean.binaryCost := by
  obtain ⟨P,ht,hc,_⟩ := signed_net hm hf
  have hh := direct_network (m:=m) finProdFinEquiv ht
  rw [show binaryCost = Cslib.Circuits.Boolean.binaryCost by funext o; cases o <;> rfl] at hc
  omega

theorem direct_paid (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    11*m - 1 + p.cost notCost ≤ k := by
  have h := direct_binary hm hf
  have hs := p.cost_binaryCost_add_notCost
  have hn := p.cost_nonconstantCost_le
  omega

theorem direct_exact (hm : 0 < m) :
    complexity interpretation (Cslib.Circuits.single (target m)) = 11*m - 1 := by
  apply le_antisymm (target_upper hm)
  apply le_complexity_iff.mpr
  intro C hC
  have hf : target m ∈ available interpretation C.program :=
    ⟨C.outputs 0,funext fun x => congrFun (hC x) 0⟩
  exact (Nat.le_add_right _ _).trans (direct_paid hm hf)

theorem singleton_batch_saving (hm : 0 < m) (N : ℕ) :
    batchCost {target m} N + m*(N/2) ≤
      N * complexity interpretation (Cslib.Circuits.single (target m)) := by
  rw [direct_exact hm]
  exact target_batch hm N

theorem singleton_price_saving (hm : 0 < m) :
    maximumPrice {target m} + (m:ℝ)/2 ≤
      complexity interpretation (Cslib.Circuits.single (target m)) := by
  rw [direct_exact hm,Nat.cast_sub (by omega)]
  push_cast
  linarith only [target_price hm]

theorem singleton_ratio (hm : 0 < m) :
    22 * maximumPrice {target m} + 1 ≤
      21 * (complexity interpretation (Cslib.Circuits.single (target m)):ℝ) := by
  rw [direct_exact hm,Nat.cast_sub (by omega)]
  push_cast
  linarith only [target_price hm]

theorem direct_sum (hm : 0 < m) :
    complexity interpretation (Cslib.Circuits.single (target m)) = 11*m - 1 ∧
    (∀ N, batchCost {target m} N + m*(N/2) ≤ N*(11*m-1)) ∧
    maximumPrice {target m} ≤ (21*(m:ℝ)-2)/2 :=
  ⟨direct_exact hm,target_batch hm,target_price hm⟩

theorem unbounded_singleton_gap (k : ℕ) :
    ∃ n, ∃ f : Wire n, maximumPrice {f} + (k:ℝ) <
      complexity interpretation (Cslib.Circuits.single f) := by
  refine ⟨_,target (2*k+1),?_⟩
  have h := singleton_price_saving (m:=2*k+1) (by omega)
  push_cast at h
  linarith only [h]

end QGCT.Gap.PairTests
