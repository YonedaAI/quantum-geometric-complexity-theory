module

public import QGCT.Masking.WitnessCost

/-!
# Counting distinct accepted functions with matching verifiers

The number counted is the number of distinct decision predicates.
Each has an actual verifier matching the easy verifier, even before
the threshold is taken. The lower bound on minimum verifier size
continues to hold if that verifier is replaced by any competitor.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

variable {n b m t k D : ℕ}

/-- The predicate has a verifier matching the reference before and
after thresholding. -/
def MatchedDecision (n b t D k : ℕ) (v : BooleanFunction (n+b)) (f : BooleanFunction n) : Prop :=
  ∃ u : BooleanFunction (n+b), decision n b t u = f ∧ WitnessMatch n b u v D ∧
    SampleAgreement f (decision n b t v) k

theorem MatchedDecision.agreement {v : BooleanFunction (n+b)} {f : BooleanFunction n}
    (h : MatchedDecision n b t D k v f) :
    Agreement f (decision n b t v) k ∧ ∃ u, decision n b t u = f ∧ Agreement u v D := by
  obtain ⟨u,hu,he,hd⟩ := h
  exact ⟨hd.agreement, u, hu, he.samples.agreement⟩

/-- At least one distinct decision predicate per hidden truth table. -/
theorem many_matched_decisions (hm : 0 < m) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (hk : (eligible a).card * k ≤ D) :
    ∃ v : BooleanFunction (width m b D + b),
      complexity interpretation (single v) ≤ checkerBudget m D a ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction (width m b D) |
        MatchedDecision (width m b D) b t D k v f}.ncard := by
  let _ : NeZero (m+b) := ⟨by omega⟩
  refine ⟨_, checker_easy D a, ?_⟩
  let F (f : BooleanFunction m) := decision (width m b D) b t (checker D a f)
  have hinj : Function.Injective F := checker_decision_injective D ht ha
  have hc : (Set.range F).ncard = 2 ^ (2 ^ m) := by
    rw [Set.ncard_range_of_injective hinj]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩
  exact ⟨_,rfl, checker_match D a f _, checker_decision_match hk f _ t⟩

theorem many_hard_decisions (hm : 8 ≤ m) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (hk : (eligible a).card * k ≤ D) :
    ∃ v : BooleanFunction (width m b D + b),
      complexity interpretation (single v) ≤ checkerBudget m D a ∧
      2 ^ (2 ^ m) - 2 ^ (3 * 2 ^ (m-2)) ≤
        {f : BooleanFunction (width m b D) | MatchedDecision (width m b D) b t D k v f ∧
          2 ^ m / (4*m) ≤ enumerationCost b (witnessCost b t f)}.ncard := by
  let _ : NeZero (m+b) := ⟨by omega⟩
  refine ⟨_, checker_easy D a, ?_⟩
  have hc := hardBases_card hm
  rw [← Set.ncard_image_of_injective _ (checker_decision_injective (m := m) D ht ha)] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨⟨_,rfl,checker_match D a f _,checker_decision_match hk f _ t⟩,
    checker_hard D ht ha hf⟩

/-- An explicit pair of actual verifiers, with a minimum-cost lower
bound on every alternative implementation of the first decision. -/
theorem exists_threshold_pair (hm : 8 ≤ m) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (hk : (eligible a).card * k ≤ D) :
    ∃ u v : BooleanFunction (width m b D + b),
      Supported (width m b D) (eligible a) u ∧ Supported (width m b D) (eligible a) v ∧
      WitnessMatch (width m b D) b u v D ∧
      SampleAgreement (decision (width m b D) b t u) (decision (width m b D) b t v) k ∧
      complexity interpretation (single v) ≤ checkerBudget m D a ∧
      2 ^ m / (4*m) ≤ enumerationCost b (witnessCost b t (decision (width m b D) b t u)) := by
  let _ : NeZero (m+b) := ⟨by omega⟩
  obtain ⟨f,hf⟩ := hard_bases_nonempty hm
  exact ⟨_, _, checker_supported D a f, checker_supported D a _, checker_match D a f _,
    checker_decision_match hk f _ t, checker_easy D a, checker_hard D ht ha hf⟩

end QGCT.Masking
