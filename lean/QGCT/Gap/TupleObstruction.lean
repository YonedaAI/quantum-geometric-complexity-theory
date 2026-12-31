module

public import QGCT.Gap.TupleRatio

/-!
# When many joint failures would imply a scalar failure

For every fixed tolerance, only a factorial-normalized small
set of fresh pools can lack a good scalar encoding. The same
encoding tests every batch and the full real price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open Balance (paid mem_paid)

variable {c : ℕ} {v : Table n d} {f : BooleanFunction m}

theorem Ratio.pull_price (h : Ratio c v f) (hv : Fresh v)
    {K : ℝ} (hk : (gates f:ℝ) ≤ K*maximumPrice {f}) (hn : 0 < maximumPrice {f}) :
    (c:ℝ)^2 * poolCost (Set.range v) ≤ factor c * K * maximumPrice (Set.range v) := by
  have hp := le_trans (by positivity : (0:ℝ) ≤ 2^d) hv.price
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [h.price,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (factor c))) hp]

theorem Ratio.pull_batch (h : Ratio c v f)
    {K : ℕ} (hk : N*gates f ≤ K*batchCost {f} N) (hn : 0 < batchCost {f} N) :
    c^2 * (N*poolCost (Set.range v)) ≤ factor c * K * batchCost (Set.range v) N := by
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [Nat.mul_le_mul_left N (h.batch N),
    Nat.mul_le_mul_left (factor c * batchCost (Set.range v) N) hk]

def Admissible (d : ℕ) (S : Pool n) := S.ncard = 2^d ∧ Disjoint S (inputs n)

def Accepts (c d : ℕ) (S : Pool n) :=
  ∃ v : Table n d, Set.range v = S ∧ Fresh v ∧ Typical c (flatten v) ∧ Ratio c v (flatten v)

def excluded (c n d : ℕ) : Set (Pool n) := {S | Admissible d S ∧ ¬ Accepts c d S}

theorem Admissible.fresh (h : Admissible d (Set.range v)) : Fresh v := by
  have he : paid (Set.range v) = (Set.range v).toFinset := by
    ext f
    rw [mem_paid,Set.mem_toFinset]
    exact ⟨fun h => h.1,fun hf => ⟨hf,Set.disjoint_left.mp h.2 hf⟩⟩
  rw [Fresh,he,← Set.ncard_eq_toFinset_card',h.1]

theorem excluded_count (hc : 0 < c) :
    ∃ m₀, ∀ n d, m₀ ≤ n+d → (excluded c n d).ncard * (2^d).factorial ≤
      (exceptional c (n+d)).ncard := by
  obtain ⟨m₀,h⟩ := Filter.eventually_atTop.mp (ratio hc)
  refine ⟨m₀,fun n d h₀ => le_of_not_gt ?_⟩
  intro hn
  have hw : UniformWidth d (excluded c n d) := fun S hS => hS.1.1
  obtain ⟨_,hS,v,rfl,hv⟩ := unlabelled_typical hw hn
  have hf := Admissible.fresh hS.1
  exact hS.2 ⟨v,rfl,hf,hv,h _ h₀ _ hv v (presents v) hf⟩

theorem obstruction (hc : 0 < c) :
    ∃ m₀, ∀ n d, m₀ ≤ n+d → ∀ L : ℕ, 8 ≤ L → 2^L ≤ n+d →
      ∀ U : Set (Pool n), (∀ S ∈ U, Admissible d S) →
        2^(2^(n+d) - (L-8)*(2^(n+d)/(n+d))) < U.ncard * (2^d).factorial →
        ∃ S ∈ U, Accepts c d S := by
  obtain ⟨a,ha⟩ := excluded_count hc
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp (exception_count hc)
  refine ⟨max a b,fun n d hm L hL hp U hu hU => ?_⟩
  by_contra! hn
  have hs : U ⊆ excluded c n d := fun S hS => ⟨hu S hS,hn S hS⟩
  apply hU.not_ge
  exact (Nat.mul_le_mul_right _ (Set.ncard_mono hs)).trans
    ((ha n d (by omega)).trans (hb _ (by omega) L hL hp))

end QGCT.Gap.Tuple
