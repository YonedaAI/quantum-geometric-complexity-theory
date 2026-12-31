module

public import QGCT.Gap.TourWires

/-!
# Exact shared complexity for low-arity antitone outputs

The answer is the number of non-unary outputs plus the
maximum size of a matching from distinct positions to
distinct outputs that use them. Arbitrary auxiliary Boolean
gates, restored reserves and batching leave this cost unchanged.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament.Decreasing

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g : BooleanFunction n} {i j : Fin n}

open Slices.Support
variable {a : Bool} {I : Finset (Fin n)}

theorem unit_sum (P : BooleanFunction n → Prop) (S : Pool n) :
    (∑ f ∈ S.toFinset, unit (P f)) = (S.toFinset.filter P).card := by
  simp only [unit,sum_boole,Nat.cast_id]

theorem bill_sum (S : Pool n) (I : Finset (Fin n)) :
    (∑ f : ↥S, bill I f.val) = Nat.card (extra S) + (Slots.touch support S.toFinset I).card := by
  rw [← sum_subtype S.toFinset (fun f => Set.mem_toFinset) (bill I)]
  simp only [bill,sum_add_distrib,unit_sum]
  congr 1
  · rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']
    congr 1
    ext f
    simp only [mem_filter,Set.mem_toFinset]
    rfl
  congr 1
  ext f; simp [Slots.touch,Meets]

theorem Family.upper_of (h : Family S) (I : Finset (Fin n)) :
    poolCost S ≤ Nat.card (extra S) + Slots.weight support S.toFinset I := by
  have hh := Synthesis.iUnion (fun f : ↥S => {f.val}) (fun f => bill I f.val)
    (fun f => (h _ f.property).step I)
  have he : (⋃ f : ↥S, ({f.val} : Pool n)) = S := by
    ext f
    simp
  rw [he,bill_sum] at hh
  have ht : poolCost S ≤ poolCost (S ∪ sources Iᶜ) := (optimalPrice n).mono Set.subset_union_left
  have := source_cost Iᶜ
  have := ht.trans (Voting.synthesis_cost hh)
  unfold Slots.weight
  omega

theorem Family.upper (h : Family S) : poolCost S ≤ count S := by
  obtain ⟨I,he⟩ := Slots.minimum_spec support S.toFinset
  rw [count,← he]
  exact h.upper_of I

theorem Family.optimal (h : Family S) : Optimal S (count S) := ⟨h.upper,h.lower⟩

theorem optimal (h : ∀ f ∈ S, Antitone f ∧ (support f).card ≤ 2) : Optimal S (count S) :=
  Family.optimal fun f hf => form (h f hf).1 (h f hf).2

theorem exact_cost (h : ∀ f ∈ S, Antitone f ∧ (support f).card ≤ 2) :
    poolCost S = count S ∧ maximumPrice S = count S ∧ ∀ N, batchCost S N = N * count S :=
  ⟨(optimal h).circuit,(optimal h).maximum,(optimal h).batch⟩

theorem max_matching (S : Pool n) :
    IsGreatest (Set.range fun M : Assignment S => Nat.card (extra S) + M.chosen.card) (count S) := by
  obtain ⟨M,hM⟩ := Slots.matching support S.toFinset
  refine ⟨⟨M,by simp only [count,hM]⟩,?_⟩
  rintro _ ⟨L,rfl⟩
  exact Nat.add_le_add_left (Slots.Matching.bound support L) _

theorem min_cover (S : Pool n) :
    IsLeast (Set.range fun I => Nat.card (extra S) + Slots.weight support S.toFinset I)
      (count S) := by
  obtain ⟨I,hi⟩ := Slots.minimum_spec support S.toFinset
  refine ⟨⟨I,by simp only [count,hi]⟩,?_⟩
  rintro _ ⟨J,rfl⟩
  exact Nat.add_le_add_left (Slots.minimum_le support _ _) _

end QGCT.Gap.Library.Tournament.Decreasing
