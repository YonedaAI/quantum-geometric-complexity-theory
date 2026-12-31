module

public import QGCT.Batch.Trace
public import QGCT.Batch.Dichotomy

/-!
# Robustness under removal of producer occurrences

The retained producers may be chosen after seeing the run. Each omitted
paid occurrence can cost at most the cap of the residual coverage price.
The sequential separation argument therefore applies to the retained
contexts, with the effective number of target copies reduced by at most
the number of omitted paid occurrences.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n D d N c w k r : ℕ} {R Q : Rules (Pool n)} {t x : BooleanFunction n}
  {E S T B : Pool n} {M : Multiset (Move (Pool n))}

theorem Template.residual_arbitrary (H : Template t D) (E : Pool n) (w : ℕ)
    (m : Move (Pool n)) (hm : m ∈ rules n) :
    H.residualLoad E w m.give ≤ H.residualLoad E w m.take + w * m.cost := by
  rcases (mem_rules _).mp hm with
    rfl | ⟨A, B, hu, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, o, v, hv, rfl⟩
  · simp [residualLoad, seed, H.residual_free]
  · simpa [residualLoad, discard] using H.residual_mono E w hu
  · simpa [exchange, residualLoad, Multiset.map_add, Multiset.sum_add] using
      H.residual_square E w A B
  · simp only [gate, residualLoad, Multiset.map_singleton, Multiset.sum_singleton, Nat.mul_one]
    exact (min_le_left _ _).trans (Nat.le_add_left _ _)

theorem Template.residual_retained (H : Template t D) (hd : 1 ≤ d)
    (hr : R ⊆ rules n) (hq : Q ⊆ R)
    (ht : t ∈ B) (h : ∀ y U, Adds Q y U → H.deps y ⊆ U)
    (hw : ∀ y ∉ B, (H.work y \ E).ncard ≤ d)
    (hb : ∀ y ∈ B, ¬ Within E ∅ y w) (m : Move (Pool n)) (hm : m ∈ R) :
    H.residualLoad E (w+1) m.give ≤ H.residualLoad E (w+1) m.take + d*m.cost +
      (if m ∉ Q ∧ m.cost ≠ 0 then w+1-d else 0) := by
  by_cases he : m ∈ Q
  · simpa only [he, not_true_eq_false, false_and, ite_false, add_zero] using
      H.residual_move hd (hq.trans hr) ht h hw hb m he
  have hu := H.residual_arbitrary E (w+1) m (hr hm)
  have hc : m.cost = 0 ∨ m.cost = 1 := by
    rcases (mem_rules _).mp (hr hm) with
      rfl | ⟨A, B, _, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, o, v, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with hc | hc <;> simp [he, hc] at hu ⊢ <;> omega

namespace Traced

/-- If none of the exceptional functions is affordable, the omitted
occurrences and the total gate count must pay for the full capped load. -/
theorem pressure (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R)
    (ht : t ∈ B) (h : ∀ x ∉ B, Within E (common Q x) x d)
    (hb : ∀ x ∈ B, ¬ Within E ∅ x w) :
    N * (w+1) ≤ d*c + omitted Q M * (w+1-d) := by
  obtain ⟨H, hu, hw⟩ := residual_template t h
  have he := u.bound (H.residual E (w+1)) (H.residual_retained hd hr hq ht hu hw hb)
  have hz : H.residual E (w+1) ∅ = 0 :=
    Nat.eq_zero_of_le_zero ((H.residual_mono E _ (Set.empty_subset _)).trans (H.residual_free E _).le)
  simpa only [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
    Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_id, hz, H.residual_full (hb t ht),
    mul_zero, zero_add] using he

theorem affordable (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R)
    (hl : d*c + omitted Q M * (w+1-d) < N * (w+1)) :
    Affordable Q t d w := by
  intro E B ht h
  by_contra! hb
  exact hl.not_ge (u.pressure hd hr hq ht h hb)

/-- The denominator counts only the surviving target copies in the
worst case. The original execution itself has all `N` copies. -/
theorem discounted (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (hn : omitted Q M < N) :
    Affordable Q t d (d*c/(N - omitted Q M)) := by
  apply u.affordable hd hr hq
  let w := d*c/(N - omitted Q M)
  have hl : d*c < (w+1) * (N - omitted Q M) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hn)).mp (Nat.lt_succ_self w)
  rw [Nat.mul_comm (w+1), Nat.sub_mul] at hl
  have hm := Nat.mul_le_mul_left (omitted Q M) (Nat.sub_le (w+1) d)
  unfold w at hl hm
  omega

theorem separated (u : Traced R (N • {∅}) (N • {{t}}) c M) (E : Pool n)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (hn : omitted Q M < N) :
    ∃ X, Separated Q t E d X ∧
      poolCost (insert t X) ≤ E.ncard + (X.ncard + 1) * (d*c/(N - omitted Q M)) := by
  obtain ⟨X, U, hu, ht⟩ := Chain.finish_of (E := E) (u.discounted hd hr hq hn) .nil
  exact ⟨X, hu.separated, hu.joint ht⟩

theorem simulate (u : Traced R (N • {∅}) (N • {{t}}) c M) (E : Pool n)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) :
    ∃ X, Separated Q t E d X ∧
      (N - omitted Q M) * complexity interpretation (single t) ≤
        (N - omitted Q M) * E.ncard + (X.ncard + 1) * d * c := by
  by_cases hn : omitted Q M < N
  · obtain ⟨X, hx, hu⟩ := u.separated E hd hr hq hn
    have hm : poolCost {t} ≤ poolCost (insert t X) :=
      (optimalPrice n).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    refine ⟨X, hx, ?_⟩
    rw [← singleton_cost_one, batchCost_one]
    apply (Nat.mul_le_mul_left _ (hm.trans hu)).trans
    rw [Nat.mul_add, Nat.mul_left_comm _ (X.ncard + 1), Nat.mul_assoc (X.ncard + 1) d]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  · refine ⟨∅, by simp [Separated], ?_⟩
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt hn)]

/-- After deleting at most half a paid occurrence per pool on average,
a factor-two slack suffices in the separated-family lower bound. -/
theorem many (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (hn : 2 * omitted Q M ≤ N)
    (hs : 2 * (r + (k + 1) * d) * c < N * complexity interpretation (single t))
    (he : E.ncard ≤ r) :
    ∃ X, Separated Q t E d X ∧ k < X.ncard := by
  have ht : 0 < complexity interpretation (single t) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hs
    omega
  have hc := cost_ge_pools hr u.run ht
  obtain ⟨X, hx, hu⟩ := u.simulate E hd hr hq
  refine ⟨X, hx, lt_of_not_ge fun hk => hs.not_ge ?_⟩
  have hl : N ≤ 2 * (N - omitted Q M) := by omega
  apply le_trans (Nat.mul_le_mul_right _ hl)
  rw [Nat.mul_assoc, Nat.mul_assoc 2]
  apply Nat.mul_le_mul_left
  apply hu.trans
  rw [Nat.add_mul r, Nat.mul_comm r]
  exact Nat.add_le_add
    (Nat.mul_le_mul ((Nat.sub_le _ _).trans hc) he)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _)))

end Traced

end QGCT.Batch
