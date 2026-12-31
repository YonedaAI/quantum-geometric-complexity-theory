module

public import QGCT.Gap.WeightedExchange

/-!
# Markov thresholds survive amortization

Charge only NOT gates and allow arbitrary free exchanges between
pools. Neither a finite batch nor its limiting average can save a
whole NOT gate per copy of any system of outputs. The same threshold
holds with any reserve restored at the end.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Voting

variable {n m b N c k : ℕ} {p : SubmodPrice n b} {S : Pool n}

abbrev inversionRules (n : ℕ) := weightedRules notCost n

theorem NotOnly.feasible (h : NotOnly p) (hb : 0 < b) :
    Feasible (inversionRules n) (score p) := by
  have hp := (feasible_iff _).mp (score_feasible p hb)
  apply (weighted_feasible_iff _ _).mpr
  refine ⟨hp.free,hp.mono,hp.square,?_⟩
  intro S o v hv
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [score,score,div_le_iff₀ hb',add_mul,div_mul_cancel₀ _ hb'.ne']
  exact_mod_cast h S o v hv

theorem inversion_reserve (h : NotOnly p) (hb : 0 < b)
    {Z : Multiset (Pool n)}
    (hr : Run (inversionRules n) (Z + N • {∅}) (Z + N • {S}) c) :
    N * p.value S ≤ c*b := by
  have hh := hr.reserve_bound (h.feasible hb)
  rw [score_empty,sub_zero,score,← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hb)] at hh
  exact_mod_cast hh

theorem inversion_run_iff (F : BitString n → BitString m) (hN : 0 < N)
    (Z : Multiset (Pool n)) (k : ℕ) :
    (∃ c : ℕ, Run (inversionRules n) (Z + N • {∅}) (Z + N • {coordinates F}) c ∧
      c ≤ N*k) ↔ ∃ q : Circuit signature n m,
        q.Computes interpretation F ∧ q.program.cost notCost ≤ k := by
  constructor
  · rintro ⟨c,hr,hc⟩
    obtain ⟨q,hq,_,he⟩ := markov_certificate F
    apply (he k).mpr
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [← Nat.mul_assoc]
    exact (inversion_reserve hq.notOnly (chainBudget_pos n) hr).trans
      (Nat.mul_le_mul_right _ hc)
  rintro ⟨q,hq,hk⟩
  exact ⟨_,((weighted_circuit_run notCost hq).smul N).left Z,Nat.mul_le_mul_left _ hk⟩

theorem inversion_batch_iff (F : BitString n → BitString m) (hN : 0 < N) (k : ℕ) :
    Batch.cost (inversionRules n) ∅ (coordinates F) N ≤ N*k ↔
      Nat.clog 2 (decrease F + 1) ≤ k := by
  have he := inversion_run_iff F hN 0 k
  rw [exists_computes_notCost_le_iff] at he
  rw [Nat.clog_le_iff_le_pow (by decide),← Nat.lt_iff_add_one_le,← he]
  simp only [zero_add]
  exact ⟨fun hh => ⟨_,cost_spec (weighted_access notCost _) _ _,hh⟩,
    fun ⟨_,hr,hc⟩ => (cost_le hr).trans hc⟩

theorem inversion_batch (F : BitString n → BitString m) (hN : 0 < N) :
    ⌈averageCost (inversionRules n) ∅ (coordinates F) N⌉₊ = Nat.clog 2 (decrease F + 1) := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le,averageCost,div_le_iff₀ (Nat.cast_pos.mpr hN),mul_comm]
  exact_mod_cast inversion_batch_iff F hN k

theorem inversion_rate (F : BitString n → BitString m) :
    ⌈rate (inversionRules n) ∅ (coordinates F)⌉₊ = Nat.clog 2 (decrease F + 1) := by
  obtain ⟨q,hq,he,_⟩ := inversion_certificate (coordinates F)
  have hl := feasible_rate_le (weighted_access notCost n)
    (hq.notOnly.feasible (chainBudget_pos n)) (coordinates F)
  rw [score_empty,sub_zero] at hl
  apply le_antisymm
  · rw [← inversion_batch F (show 0 < 0+1 by decide)]
    exact Nat.ceil_mono (rate_le _ _ _ 0)
  rw [← inversion_coordinates,← he]
  apply Nat.ceil_le.mpr
  have hu := hl.trans (Nat.le_ceil _)
  exact_mod_cast hu

theorem markov_batch_complexity (F : BitString n → BitString m) (hN : 0 < N) :
    ecomplexityFrom interpretation notCost F id =
      (⌈averageCost (inversionRules n) ∅ (coordinates F) N⌉₊ : ℕ∞) ∧
    ecomplexityFrom interpretation notCost F id =
      (⌈rate (inversionRules n) ∅ (coordinates F)⌉₊ : ℕ∞) := by
  rw [inversion_batch F hN,inversion_rate,ecomplexityFrom_notCost_eq_clog]
  exact ⟨rfl,rfl⟩

end QGCT.Gap.Slices
