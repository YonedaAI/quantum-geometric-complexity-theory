module

public import QGCT.Batch.Pools

/-!
# Operational batch complexity

A batch starts at exactly `N` empty pools and succeeds as soon as every
pool contains the target. Conservation prevents success by losing pools.
Free disposal makes the minimum identical to that for ending at exactly
`N` copies of the target. At batch size one this is ordinary shared-gate
complexity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n N c : ℕ} {T : Pool n}

/-- A successful operational batch, allowing extra wires at the end. -/
def Produces (T : Pool n) (N c : ℕ) : Prop :=
  ∃ A, Run (rules n) (N • {∅}) A c ∧ ∀ S ∈ A, T ⊆ S

theorem trim (A : Multiset (Pool n)) (h : ∀ S ∈ A, T ⊆ S) :
    Run (rules n) A (A.card • {T}) 0 := by
  induction A using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero, zero_nsmul]; exact .refl _
  | cons S A ih =>
    have hs := discard_run (h S (Multiset.mem_cons_self _ _))
    have ht := ih fun U hu => h U (Multiset.mem_cons.mpr (Or.inr hu))
    rw [Multiset.card_cons, succ_nsmul', ← Multiset.singleton_add]
    exact hs.add ht

theorem produces_iff :
    Produces T N c ↔ Run (rules n) (N • {∅}) (N • {T}) c := by
  constructor
  · rintro ⟨A, h, ht⟩
    have hc := h.card (conservative n)
    rw [Multiset.card_nsmul, Multiset.card_singleton, Nat.mul_one] at hc
    have hu := trim A ht
    rw [hc] at hu
    exact h.trans hu
  · intro h
    refine ⟨_, h, fun S hs => ?_⟩
    have he := Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hs).2
    rw [he]

def batchCost (T : Pool n) (N : ℕ) : ℕ := sInf {c | Produces T N c}

theorem batchCost_eq (T : Pool n) (N : ℕ) :
    batchCost T N = cost (rules n) ∅ T N := by
  simp only [batchCost, cost, produces_iff]

theorem batchCost_spec (T : Pool n) (N : ℕ) : Produces T N (batchCost T N) := by
  rw [batchCost_eq, produces_iff]
  exact cost_spec (access n) T N

theorem batchCost_le (h : Produces T N c) : batchCost T N ≤ c := by
  rw [batchCost_eq]
  exact cost_le (produces_iff.mp h)

theorem batchCost_subadd (T : Pool n) (M N : ℕ) :
    batchCost T (M + N) ≤ batchCost T M + batchCost T N := by
  simp only [batchCost_eq]
  exact cost_subadd (access n) T M N

theorem batchCost_upper (T : Pool n) (N : ℕ) : batchCost T N ≤ N * poolCost T :=
  batchCost_le (produces_iff.mpr ((pool_run T).smul N))

/-- With one pool the binary exchange cannot fire. Consequently every
ordinary shared-wire price is sound at that batch size. -/
theorem one_pool_sound (p : Price n) {A B : Multiset (Pool n)}
    (h : Run (rules n) A B c) (ha : A.card = 1) :
    (B.map p.value).sum ≤ (A.map p.value).sum + c := by
  induction h with
  | refl => simp
  | cons m hm Z _ ih =>
    have hc := conservative n m hm
    have hz : (m.give + Z).card = 1 := by
      rw [Multiset.card_add, hc, ← Multiset.card_add]
      exact ha
    have hu := ih hz
    have hs : (m.give.map p.value).sum ≤ (m.take.map p.value).sum + m.cost := by
      rcases (mem_rules _).mp hm with rfl | ⟨S, U, ht, rfl⟩ | ⟨S, U, rfl⟩ | ⟨S, o, v, hv, rfl⟩
      · simp [seed, p.free]
      · simpa [discard] using p.mono ht
      · simp [exchange] at ha
      · simpa [gate] using p.step S o v hv
    simp only [Multiset.map_add, Multiset.sum_add] at hu ⊢
    omega

theorem batchCost_one (T : Pool n) : batchCost T 1 = poolCost T := by
  apply le_antisymm (by simpa using batchCost_upper T 1)
  have hr := produces_iff.mp (batchCost_spec T 1)
  simp only [one_nsmul] at hr
  have h := one_pool_sound (optimalPrice n) hr (Multiset.card_singleton _)
  have he : (optimalPrice n).value ∅ = 0 := Nat.eq_zero_of_le_zero
    (((optimalPrice n).mono (Set.empty_subset _)).trans (optimalPrice n).free.le)
  change (optimalPrice n).value T ≤ batchCost T 1
  simpa only [Multiset.map_singleton, Multiset.sum_singleton, he, zero_add] using h

theorem singleton_cost_one (f : BooleanFunction n) :
    batchCost {f} 1 = complexity interpretation (single f) := by
  rw [batchCost_one]
  exact optimalPrice_singleton f

end QGCT.Batch
