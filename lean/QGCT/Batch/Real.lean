module

public import QGCT.Batch.Characterization
public import QGCT.LinearRank.Gates

/-!
# Real submodular prices have the same optimum

A real polymatroid need not be rationally rounded. Summing its gate
inequality along the exact reserve certificate bounds its value directly.
Conversely the maximizing integer price, divided by its positive budget,
is itself a feasible real polymatroid.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open Cslib Cslib.Circuits
open QGCT.LinearRank (Rank GateBound)

variable {n b : ℕ} {r : ℝ} {p : Rank (BooleanFunction n)}

def realLoad (p : Rank (BooleanFunction n)) (A : Multiset (Pool n)) : ℝ :=
  (A.map p.value).sum

theorem real_move (g : GateBound p r) (h : p.value (inputs n) = 0)
    (m : Move (Pool n)) (hm : m ∈ rules n) :
    realLoad p m.give ≤ realLoad p m.take + m.cost * r := by
  rcases (mem_rules _).mp hm with rfl | ⟨S, T, ht, rfl⟩ | ⟨S, T, rfl⟩ | ⟨S, o, v, hv, rfl⟩
  · simp [realLoad, seed, h, p.empty]
  · simpa [realLoad, discard] using p.mono ht
  · simpa [realLoad, exchange, Multiset.map_add, Multiset.sum_add] using p.square S T
  · simpa only [realLoad, gate, Multiset.map_singleton, Multiset.sum_singleton, Nat.cast_one,
      one_mul] using! g.step S o v hv

theorem Run.real_sound {A B : Multiset (Pool n)} {c : ℕ} (u : Run (rules n) A B c)
    (g : GateBound p r) (h : p.value (inputs n) = 0) :
    realLoad p B ≤ realLoad p A + c * r := by
  have ha (U V : Multiset (Pool n)) :
      realLoad p (U + V) = realLoad p U + realLoad p V := by
    simp [realLoad]
  induction u with
  | refl => simp
  | cons m hm Z _ ih =>
    rw [ha] at ih
    rw [ha, Nat.cast_add]
    linarith [real_move g h m hm]

/-- An arbitrary real rank satisfying the gate conditions is bounded by
the rational optimum, even for nonintegral or zero gate allowances. -/
theorem real_price_bound (g : GateBound p r) (h : p.value (inputs n) = 0) (T : Pool n) :
    p.value T ≤ maximumPrice T * r := by
  obtain ⟨b, hb, P, he, Z, k, c, hk, hr, hc⟩ := exact_certificate T
  have hu := hr.real_sound g h
  simp only [realLoad, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, p.empty, nsmul_eq_mul] at hu
  have hq : (k : ℝ) * maximumPrice T = c := by
    rw [← he, ← mul_div_assoc, div_eq_iff (show (b : ℝ) ≠ 0 from (Nat.cast_pos.mpr hb).ne')]
    exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  rw [← mul_assoc, hq]
  linarith

def normalizedRank (P : SubmodPrice n b) : Rank (BooleanFunction n) where
  value S := (P.value S : ℝ) / b
  empty := by
    have ht : P.value ∅ = 0 :=
      Nat.eq_zero_of_le_zero ((P.mono (Set.empty_subset _)).trans P.free.le)
    rw [ht, Nat.cast_zero, zero_div]
  mono _ _ h := div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.mono h)) (Nat.cast_nonneg _)
  square S T := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast P.submod S T

theorem normalized_free (P : SubmodPrice n b) : (normalizedRank P).value (inputs n) = 0 := by
  simp [normalizedRank, P.free]

theorem normalized_gate (P : SubmodPrice n b) (hb : 0 < b) :
    GateBound (normalizedRank P) 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨zero_le_one, ?_⟩
  intro S o v hv
  have he : (P.value (insert (applyGate o v) S) : ℝ) ≤ P.value S + (b : ℝ) :=
    by exact_mod_cast P.step S o v hv
  simpa only [normalizedRank, add_div, div_self hb'.ne'] using!
    div_le_div_of_nonneg_right he hb'.le

/-- Real scores and rational scores have exactly the same greatest element. -/
theorem greatest_real_score (T : Pool n) :
    IsGreatest {x : ℝ | ∃ p : Rank (BooleanFunction n),
      p.value (inputs n) = 0 ∧ GateBound p 1 ∧ p.value T = x} (maximumPrice T) := by
  obtain ⟨b, hb, P, hp⟩ := maximumPrice_attained T
  refine ⟨⟨normalizedRank P, normalized_free P, normalized_gate P hb, hp⟩, ?_⟩
  rintro _ ⟨q, hq, gq, rfl⟩
  simpa only [mul_one] using real_price_bound gq hq T

end QGCT.Batch
