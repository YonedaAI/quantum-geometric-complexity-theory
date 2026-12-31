module

public import QGCT.Gap.PairTriggers
public import QGCT.Gap.PairExact

/-!
# A structural requirement on unrestricted circuits

Every gate saved below the positive optimum costs some
activity at negations, witnessed on mutually disjoint
sets of at most two blocks. For circuits attaining the
two-copy rate, the number of such witnesses is linear.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {p : Program signature (m*7) k}

/-- This statement is independent of the basis of any upper bound
construction. It applies to the actual program supplied. -/
theorem trigger_budget (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    11*m ≤ p.cost binaryCost + 1 + 8*width (layout m) (negatives p) := by
  obtain ⟨K,hk,he,hu⟩ := maximal (layout m) (negatives p)
  have h := target_lower hm hf _ (quiet_check (p:=p) hu).1
  have hc := card_sdiff_add_card_eq_card (subset_univ (K.biUnion id))
  rw [card_univ,Fintype.card_fin] at hc
  have hs := hk.card
  omega

theorem charged_budget (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    11*m + p.cost notCost ≤ k + 1 + 8*width (layout m) (negatives p) := by
  have h := trigger_budget hm hf
  have hs : p.cost binaryCost + p.cost notCost ≤ k := by
    rw [show binaryCost = Cslib.Circuits.Boolean.binaryCost by funext o; cases o <;> rfl,
      Program.cost_binaryCost_add_notCost]
    exact p.cost_nonconstantCost_le
  omega

theorem localized (hm : 0 < m) (hf : target m ∈ available interpretation p) {t : ℕ}
    (ht : ∀ x ∈ negatives p, width (layout m) {x} ≤ t) :
    11*m ≤ p.cost binaryCost + 1 + 8*t*p.cost notCost := by
  have he : width (layout m) (negatives p) ≤ t*p.cost notCost := calc
    _ ≤ ∑ x ∈ negatives p, width (layout m) {x} := width_le_sum _ _
    _ ≤ ∑ _x ∈ negatives p, t := sum_le_sum ht
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ (negatives_card p)
  rw [mul_assoc]
  exact (trigger_budget hm hf).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)

/-- Even matching the actual two-copy batch requires many disjoint
negation triggers on inputs of Hamming weight two or one. -/
theorem matching_batch (hm : 0 < m) (hf : target m ∈ available interpretation p)
    (hb : 2*k ≤ batchCost {target m} 2) :
    ∃ K, Packing (layout m) (negatives p) K ∧
      m + 2*p.cost notCost ≤ 16*K.card := by
  obtain ⟨K,hk,he,_⟩ := maximal (layout m) (negatives p)
  have h := charged_budget hm hf
  have hc := target_batch hm 2
  exact ⟨K,hk,by omega⟩

/-- The gap to a particular program includes the full cost of its
negations. Each disjoint trigger can offset at most eight gates. -/
theorem batch_defect (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    batchCost {target m} 2 + m + 2*p.cost notCost ≤
      2*k + 16*width (layout m) (negatives p) := by
  have h := charged_budget hm hf
  have hc := target_batch hm 2
  omega

theorem price_defect (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    2*maximumPrice {target m} + m + 2*(p.cost notCost:ℝ) ≤
      2*k + 16*(width (layout m) (negatives p):ℝ) := by
  have he : (batchCost {target m} 2:ℝ) + m + 2*(p.cost notCost:ℝ) ≤
      2*k + 16*(width (layout m) (negatives p):ℝ) := by exact_mod_cast batch_defect hm hf
  linarith only [he,two_pool_price {target m}]

theorem witnesses (hm : 0 < m) (hf : target m ∈ available interpretation p)
    (he : (k:ℝ) ≤ maximumPrice {target m}) :
    ∃ K, Packing (layout m) (negatives p) K ∧ m + 2*p.cost notCost ≤ 16*K.card := by
  apply matching_batch hm hf
  have hh : (2:ℝ)*k ≤ batchCost {target m} 2 := by
    linarith only [he,two_pool_price {target m}]
  exact_mod_cast hh

theorem ordinary_or_witnesses (hm : 0 < m) :
    maximumPrice {target m} < (complexity interpretation (Cslib.Circuits.single (target m)):ℝ) ∨
      ∃ k, ∃ q : Program signature (m*7) k,
        k = complexity interpretation (Cslib.Circuits.single (target m)) ∧
        target m ∈ available interpretation q ∧
        ∃ K, Packing (layout m) (negatives q) K ∧ m + 2*q.cost notCost ≤ 16*K.card := by
  by_cases h : maximumPrice {target m} <
      (complexity interpretation (Cslib.Circuits.single (target m)):ℝ)
  · exact Or.inl h
  right
  obtain ⟨q,hq⟩ := poolCost_spec ({target m} : Pool (m*7))
  have hf := hq (Set.mem_singleton _)
  have hc : poolCost {target m} = complexity interpretation (Cslib.Circuits.single (target m)) := by
    rw [← batchCost_one,singleton_cost_one]
  exact ⟨_,q,hc,hf,witnesses hm hf (hc.symm ▸ le_of_not_gt h)⟩

end QGCT.Gap.PairTests
