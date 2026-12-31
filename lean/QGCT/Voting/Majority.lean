module

public import QGCT.Voting.Threshold

/-!
# Strict majority with a linear number of additional shared gates

Votes are indexed, so repeated wires contribute with their multiplicity.
An empty vote or an exact tie returns false. The majority synthesis
retains all existing wires and applies to arbitrary prior programs.
-/

@[expose] public section

namespace QGCT.Voting

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n L : ℕ} {S : Pool n}

/-- The pointwise strict majority of an indexed family of Boolean functions. -/
def majority (v : Fin L → BooleanFunction n) : BooleanFunction n :=
  fun x => decide (L / 2 < (univ.filter (fun i => v i x = true)).card)

theorem majority_true (v : Fin L → BooleanFunction n) (x : BitString n) :
    majority v x = true ↔ L / 2 < (univ.filter (fun i => v i x = true)).card :=
  decide_eq_true_iff

theorem majority_threshold (v : Fin L → BooleanFunction n) :
    majority v = threshold (L/2 + 1) (List.ofFn v) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [majority, threshold, tally_ofFn]

theorem majority_synthesis (v : Fin L → BooleanFunction n) (hs : ∀ i, v i ∈ S) :
    Synthesis interpretation S {majority v} (9 * (L - 1) + 1) := by
  have he : wires (List.ofFn v) ⊆ S := by
    rw [wires_ofFn]
    exact Set.range_subset_iff.mpr hs
  rw [majority_threshold]
  simpa only [List.length_ofFn] using threshold_synthesis (L/2 + 1) (List.ofFn v) he

theorem majority_insert (v : Fin L → BooleanFunction n) (hs : ∀ i, v i ∈ S) :
    poolCost (insert (majority v) S) ≤ poolCost S + (9 * (L - 1) + 1) := by
  rw [← Set.singleton_union]
  exact synthesis_cost (majority_synthesis v hs)

theorem majority_cost (v : Fin L → BooleanFunction n) :
    poolCost (insert (majority v) (↑(univ.image v) : Pool n)) ≤
      poolCost (↑(univ.image v) : Pool n) + (9 * (L - 1) + 1) :=
  majority_insert v (fun i => mem_image_of_mem v (mem_univ i))

theorem majority_linear (v : Fin L → BooleanFunction n) :
    poolCost (insert (majority v) (↑(univ.image v) : Pool n)) ≤
      poolCost (↑(univ.image v) : Pool n) + 16 * (L + 1) :=
  (majority_cost v).trans (Nat.add_le_add_left (by omega) _)

/-- A single shared circuit can compute the strict majority of arbitrary
Boolean functions given bounds only on the individual complexities. -/
theorem majority_complexity (v : Fin L → BooleanFunction n) :
    complexity interpretation (single (majority v)) ≤
      (∑ i, complexity interpretation (single (v i))) + (9 * (L - 1) + 1) := by
  rw [← optimalPrice_singleton]
  have hm := (optimalPrice n).mono (show ({majority v} : Pool n) ⊆
    insert (majority v) (↑(univ.image v) : Pool n) by simp)
  exact hm.trans ((majority_cost v).trans (Nat.add_le_add_right (image_cost v) _))

theorem majority_circuit (v : Fin L → BooleanFunction n) :
    ∃ C : Circuit signature n 1, C.Computes interpretation (single (majority v)) ∧
      C.size ≤ (∑ i, complexity interpretation (single (v i))) + (9 * (L - 1) + 1) := by
  obtain ⟨C, hC, hc⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (majority v))
  exact ⟨C, hC, hc.le.trans (majority_complexity v)⟩

theorem majority_correct (v : Fin L → BooleanFunction n) (x : BitString n) (b : Bool)
    (h : 2 * (univ.filter (fun i => v i x ≠ b)).card < L) : majority v x = b := by
  have he := card_filter_add_card_filter_not (s := univ) (fun i => v i x = true)
  simp only [card_univ, Fintype.card_fin] at he
  cases b with
  | false =>
    simp only [Bool.not_eq_false] at h
    simp only [majority, decide_eq_false_iff_not]
    omega
  | true =>
    simp only [ne_eq] at h
    rw [majority_true]
    omega

end QGCT.Voting
