module

public import QGCT.Gap.ExactOrSpectrum

/-!
# Exact direct sum for unrestricted single-output circuits

For every nonconstant ground function, disjoining m
independent seven-bit predicates translates the whole
joint feasibility region in length, binary gate count
and NOT count by (11m,11m,0). This includes all
nonnegative binary and NOT weights. The batch saves
one per block per pair.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem chain_recover (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      j + 11*m ≤ k ∧ q.cost bcost + 11*m ≤ p.cost bcost := by
  obtain ⟨j,q,hq,hj,hb,_⟩ := chain_recover_joint hg hp
  exact ⟨j,q,hq,hj,hb⟩

theorem chain_budgets (hg : ¬ Static g) (m c d : ℕ) :
    DualBudget (chain g m) (c+11*m) (d+11*m) ↔ DualBudget g c d := by
  refine ⟨?_,(dual_budget hg m c d).1⟩
  rintro ⟨k,p,hp,hk,hb⟩
  obtain ⟨j,q,hq,hc,hd⟩ := chain_recover hg hp
  exact ⟨_,q,hq,by omega,by omega⟩

theorem joined_ordinary (e : Vertex ⊕ Fin r ≃ Fin n) (hg : ¬ Static g) :
    poolCost {joined e g} = poolCost {g} + 11 := by
  have hh := (joined_size e hg).2
  rw [← optimalPrice_singleton,← optimalPrice_singleton] at hh
  refine le_antisymm hh ?_
  obtain ⟨p,hp⟩ := poolCost_spec ({joined e g} : Pool n)
  obtain ⟨j,q,hq,hj,_⟩ := ExactOr.recover hg (hp (Set.mem_singleton _))
  exact (Nat.add_le_add_right (poolCost_le q (Set.singleton_subset_iff.mpr hq)) _).trans hj

theorem chain_pool (hg : ¬ Static g) (m : ℕ) :
    poolCost {chain g m} = poolCost {g} + 11*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chain,joined_ordinary _ (chain_nonstatic hg m),ih,Nat.mul_succ,← Nat.add_assoc]

theorem chain_complexity (hg : ¬ Static g) (m : ℕ) :
    complexity interpretation (Cslib.Circuits.single (chain g m)) =
      complexity interpretation (Cslib.Circuits.single g) + 11*m := by
  rw [← optimalPrice_singleton,← optimalPrice_singleton]
  exact chain_pool hg m

theorem chain_gap_exact (hg : ¬ Static g) (m : ℕ) :
    maximumPrice {chain g m} + (poolCost {g}:ℝ) + (m:ℝ)/2 ≤
      (poolCost {chain g m}:ℝ) + maximumPrice {g} := by
  rw [chain_pool hg]
  push_cast
  linarith only [chain_price g m]

theorem chain_savings (hg : ¬ Static g) (m N : ℕ) :
    batchCost {chain g m} N + N*poolCost {g} + m*(N/2) ≤
      N*poolCost {chain g m} + batchCost {g} N := by
  rw [chain_pool hg,Nat.mul_add N]
  have := chain_batch g m N
  omega

theorem exact_transfer (hg : ¬ Static g) (m : ℕ) :
    ∃ f : Wire (r+7*m), ¬ Static f ∧
      poolCost {f} = poolCost {g} + 11*m ∧
      binarySize f = binarySize g + 11*m ∧ minimumNot f = minimumNot g ∧
      (∀ c d, DualBudget f (c+11*m) (d+11*m) ↔ DualBudget g c d) ∧
      (∀ N, batchCost {f} N + m*(N/2) ≤ batchCost {g} N + N*(11*m)) ∧
      maximumPrice {f} ≤ maximumPrice {g} + 21*(m:ℝ)/2 :=
  ⟨chain g m,chain_nonstatic hg m,chain_pool hg m,chain_exact hg m,chain_inversion g m,
    chain_budgets hg m,chain_batch g m,chain_price g m⟩

theorem chain_recover_counts (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      q.cost bcost + 11*m ≤ p.cost bcost ∧
      q.cost bcost + q.cost notCost + 11*m ≤ p.cost bcost + p.cost notCost := by
  obtain ⟨j,q,hq,_,hb,hn⟩ := chain_recover_joint hg hp
  exact ⟨j,q,hq,hb,by omega⟩

theorem chain_recover_minimal (hg : ¬ Static g) {p : Program signature (r+7*m) k}
    (hp : chain g m ∈ available interpretation p) (hb : p.cost bcost = binarySize (chain g m)) :
    ∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      q.cost bcost = binarySize g ∧ q.cost notCost ≤ p.cost notCost := by
  obtain ⟨j,q,hq,hc,hd⟩ := chain_recover_counts hg hp
  rw [chain_exact hg] at hb
  have := binary_le hq
  exact ⟨_,q,hq,by omega,by omega⟩


theorem chain_binary_not (hg : ¬ Static g) (m b : ℕ) :
    (∃ k, ∃ p : Program signature (r+7*m) k, chain g m ∈ available interpretation p ∧
      p.cost bcost = binarySize (chain g m) ∧ p.cost notCost ≤ b) ↔
    (∃ j, ∃ q : Program signature r j, g ∈ available interpretation q ∧
      q.cost bcost = binarySize g ∧ q.cost notCost ≤ b) := by
  constructor
  · rintro ⟨k,p,hp,hb,ht⟩
    obtain ⟨j,q,hq,hq',hu⟩ := chain_recover_minimal hg hp hb
    exact ⟨j,q,hq,hq',hu.trans ht⟩
  rintro ⟨j,q,hq,hb,ht⟩
  obtain ⟨p,hp,hc,hu⟩ := lift_program m hq
  exact ⟨_,p,hp,by rw [hc,hb,chain_exact hg],hu.le.trans ht⟩

variable {α β : ℝ}

theorem chain_weighted_all (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : ¬ Static g) (m : ℕ) :
    weighted α β (chain g m) = weighted α β g + (11:ℝ)*m*α := by
  refine le_antisymm (weighted_upper ha hb _ _) ?_
  apply le_weighted
  intro k p hp
  obtain ⟨j,q,hq,_,hc,hd⟩ := chain_recover_joint hg hp
  have hh := weighted_le ha hb hq
  have hc' : (q.cost bcost:ℝ) + 11*m ≤ p.cost bcost := by exact_mod_cast hc
  have hd' : (q.cost notCost:ℝ) ≤ p.cost notCost := by exact_mod_cast hd
  unfold amount at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hc' ha,mul_le_mul_of_nonneg_left hd' hb]

theorem chain_weighted (hb : 0 ≤ β) (hle : β ≤ α) (hg : ¬ Static g) (m : ℕ) :
    weighted α β (chain g m) = weighted α β g + (11:ℝ)*m*α :=
  chain_weighted_all (hb.trans hle) hb hg m

theorem exact_spectrum_transfer (hg : ¬ Static g) (m : ℕ) :
    ∃ f : Wire (r+7*m), ¬ Static f ∧
      poolCost {f} = poolCost {g} + 11*m ∧
      (∀ k b t, GateCounts f k b t ↔
        ∃ j d, k = j + 11*m ∧ b = d + 11*m ∧ GateCounts g j d t) ∧
      (∀ α β, 0 ≤ α → 0 ≤ β → weighted α β f = weighted α β g + (11:ℝ)*m*α) ∧
      (∀ N, batchCost {f} N + m*(N/2) ≤ batchCost {g} N + N*(11*m)) ∧
      maximumPrice {f} ≤ maximumPrice {g} + 21*(m:ℝ)/2 :=
  ⟨chain g m,chain_nonstatic hg m,chain_pool hg m,chain_spectrum hg m,
    fun _ _ ha hb => chain_weighted_all ha hb hg m,chain_batch g m,chain_price g m⟩
end QGCT.Gap.PairTests.Isolation