module

public import QGCT.Catalog.Neutral
public import QGCT.Catalog.Internal

/-!
# The helper budget of a pool

Subtract the number of distinct requested noninputs from true cost.
The difference counts exactly the unwanted wires in a shortest shared
program. Charge only the requested noninputs and a bounded number of
helpers, subject to the true cost ceiling.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

variable {S T : Pool m} {f : BooleanFunction m}

def outputs (S : Pool m) := (S \ inputs m).ncard

def helpers (S : Pool m) := poolCost S - outputs S

theorem outputs_count (S : Pool m) :
    outputs S = (S ∪ inputs m).ncard - m := by
  have he : S \ inputs m = (S ∪ inputs m) \ inputs m := by
    ext f
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [outputs,he,Set.ncard_sdiff Set.subset_union_right,inputs_card]

theorem outputs_inputs (S : Pool m) : outputs (S ∪ inputs m) = outputs S := by
  rw [outputs_count,outputs_count,Set.union_assoc,Set.union_self]

theorem helpers_inputs (S : Pool m) : helpers (S ∪ inputs m) = helpers S := by
  rw [helpers,helpers,cost_inputs,outputs_inputs]

theorem outputs_le (S : Pool m) : outputs S ≤ poolCost S := by
  rw [outputs_count]
  have := pool_card_le (S ∪ inputs m)
  rw [cost_inputs] at this
  omega

theorem add_helpers (S : Pool m) : outputs S + helpers S = poolCost S :=
  Nat.add_sub_of_le (outputs_le S)

theorem outputs_mono (h : S ⊆ T) : outputs S ≤ outputs T :=
  Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left h)

theorem outputs_step (S : Pool m) (f : BooleanFunction m) :
    outputs (insert f S) ≤ outputs S + 1 := by
  apply le_trans _ (Set.ncard_insert_le f (S \ inputs m))
  refine Set.ncard_le_ncard ?_
  rintro g ⟨hg|hg,h⟩
  · exact Or.inl hg
  exact Or.inr ⟨hg,h⟩

theorem outputs_fresh (hf : f ∉ S) (hi : inputs m ⊆ S) :
    outputs (insert f S) = outputs S + 1 := by
  have hu : f ∉ inputs m := fun h => hf (hi h)
  have he : insert f S \ inputs m = insert f (S \ inputs m) := by
    ext g
    by_cases he : g = f
    · subst g; simp [hu]
    simp [he]
  rw [outputs,outputs,he,Set.ncard_insert_of_notMem (by exact fun h => hf h.1)]

theorem outputs_singleton (hf : f ∉ inputs m) : outputs {f} = 1 := by
  have he : ({f} : Pool m) \ inputs m = {f} := by
    ext g
    by_cases h : g = f <;> simp [h,hf]
  rw [outputs,he,Set.ncard_singleton]

theorem internal_helpers (h : Internal S) : helpers S = 0 := by
  rw [helpers,outputs_count,Set.union_eq_self_of_subset_right h.1,← h.cost]
  omega

theorem precise (h : S ⊆ T) (ht : Internal T) (he : poolCost S = poolCost T) :
    (T \ (S ∪ inputs m)).ncard = helpers S := by
  have hu := Set.union_subset h ht.1
  rw [Set.ncard_sdiff hu,helpers,outputs_count,he,← ht.cost]
  have hb := Set.ncard_le_ncard (show inputs m ⊆ S ∪ inputs m from Set.subset_union_right)
  rw [inputs_card] at hb
  omega

theorem shortest (S : Pool m) :
    ∃ P : Program signature m (poolCost S), S ⊆ available interpretation P ∧
      (available interpretation P \ (S ∪ inputs m)).ncard = helpers S := by
  obtain ⟨P,hP⟩ := poolCost_spec S
  have hc : poolCost S = poolCost (available interpretation P) :=
    le_antisymm ((optimalPrice _).mono hP) (poolCost_le P Set.Subset.rfl)
  exact ⟨P,hP,precise hP (Internal.available P) hc⟩

/-- A price agrees with real gate complexity on every pool needing
at most h additional helpers in a shortest computation. -/
def Calibrated (p : Price m) (h : ℕ) :=
  ∀ S : Pool m, helpers S ≤ h → p.value S = poolCost S

def charged (m h : ℕ) : Price m where
  value S := min (poolCost S) (outputs S + h)
  mono _ _ hs := min_le_min ((optimalPrice m).mono hs) (Nat.add_le_add_right (outputs_mono hs) _)
  free := by rw [show poolCost (inputs m) = 0 from (optimalPrice m).free,zero_min]
  step S o v hv := by
    have hu : poolCost (insert (applyGate o v) S) ≤ poolCost S + 1 :=
      (optimalPrice m).step S o v hv
    have := outputs_step S (applyGate o v)
    omega

theorem charged_value (m h : ℕ) (S : Pool m) :
    (charged m h).value S = min (poolCost S) (outputs S + h) := rfl

theorem charged_neutral (m h : ℕ) : Neutral (charged m h) := by
  intro S
  rw [charged_value,charged_value,cost_inputs,outputs_inputs]

theorem charged_agrees (m h : ℕ) : Calibrated (charged m h) h := by
  intro S hs
  rw [charged_value]
  have := add_helpers S
  omega

theorem charged_singleton (h : ℕ) (f : BooleanFunction m) :
    (charged m h).value {f} = min (complexity interpretation (single f)) (h+1) := by
  rw [charged_value]
  have hc : poolCost {f} = complexity interpretation (single f) := optimalPrice_singleton f
  by_cases hf : f ∈ inputs m
  · have hz : poolCost {f} ≤ 0 :=
      ((optimalPrice m).mono (Set.singleton_subset_iff.mpr hf)).trans (optimalPrice m).free.le
    omega
  rw [outputs_singleton hf,Nat.add_comm 1 h,hc]

end Sparse

end QGCT.Catalog
