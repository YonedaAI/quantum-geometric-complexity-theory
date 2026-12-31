module

public import QGCT.Quantum.ScopeExcess

/-!
# Two charges for discarded gates

Each ordinary active input uses at least two slots. Discarded gates
offer at most two slots each. A second estimate reserves a slot
for each discarded gate that is used outside mask gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

lemma outDeg_cover {w : Wire n C.size} {B D : Finset (Fin C.size)}
    (h : ∀ p : C.Slot, C.slotWire p = w → p.1 ∈ B ∨ p.1 ∈ D) :
    C.outDeg w ≤ degree C B w + degree C D w := by
  rw [Circuit.outDeg_eq_card_filter]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  have he := (mem_filter.mp hp).2
  rcases h p he with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_slots C _).mpr h,he⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_slots C _).mpr h,he⟩)

lemma ordinary_slots :
    2*(A \ M.S).card ≤ Z.intake + ∑ i, degree C Z.discarded (.input i) := by
  unfold intake
  rw [← sum_add_distrib,mul_comm,← smul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
  intro i hi
  refine (M.multiple _ hi).trans (outDeg_cover fun p hp => ?_)
  by_cases h : p.1 ∈ Z.retained
  · exact Or.inl (mem_sdiff.mpr ⟨h,fun hm => (mem_sdiff.mp hi).2 (M.marked_input hm hp)⟩)
  exact Or.inr (mem_compl.mpr h)

lemma mask_slots (M : Masking C A) :
    (∑ g, degree C M.read.marked (.gate g)) ≤ M.S.card := by
  have h := slot_count C M.read.marked
  rw [M.marked_card] at h
  have hs : M.S.card ≤ ∑ i, degree C M.read.marked (.input i) := by
    calc
      _ = ∑ _ ∈ M.S, 1 := by simp
      _ ≤ _ := by
        refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
        intro i hi
        exact (degree_pos _ _).mpr ⟨M.read.slot ⟨i,hi⟩,M.read.marker_mem _,M.read.source _⟩
  omega

lemma discarded_slots (hn : C.NoDeadGates) :
    Z.discarded.card ≤ (∑ g, degree C Z.discarded (.gate g)) + M.S.card := by
  refine le_trans ?_ (Nat.add_le_add_left (mask_slots M) _)
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ Z.discarded, 1 := by simp
    _ ≤ _ := by
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
      intro g hg
      have h := Unbranched.gate_used hn g
      have he : g ≠ M.out := fun he => (mem_compl.mp hg) (he.symm ▸ Z.out_retained)
      simp [Unbranched.uses,M.output,he] at h
      refine h.trans_le (outDeg_cover fun p hp => ?_)
      by_cases hm : p.1 ∈ M.read.marked
      · exact Or.inr hm
      exact Or.inl (mem_compl.mpr fun ht => (mem_compl.mp hg)
        (Z.retained_earlier (mem_sdiff.mpr ⟨ht,hm⟩) hp))

theorem discarded_budget (hn : C.NoDeadGates) :
    2*(A \ M.S).card ≤ Z.intake + 2*Z.discarded.card ∧
    2*(A \ M.S).card ≤ Z.intake + Z.discarded.card + M.S.card := by
  have := Z.discarded_slots hn
  have := Z.ordinary_slots
  have := slot_count C Z.discarded
  omega

end QGCT.Quantum.Scope.Masking.Anchors
