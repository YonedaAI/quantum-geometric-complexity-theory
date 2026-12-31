module

public import QGCT.Gap.RankExchange
public import QGCT.Gap.InversionLower

/-!
# Incomplete rank partitions and a free exchange

A pool omitting boundary i has no drop from rank i to i+1 on any
comparable pair. Two pools whose omissions are disjoint recover the
target in their union, leaving the combined omissions in their
intersection. If no two omitted boundaries are adjacent, their
combined repair takes at most one negation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k i : ℕ} {S : Pool n} {A B : Set ℕ} {x y : BitString n}

def partitionPool (r : BitString n → ℕ) (A : Set ℕ) : Pool n :=
  {f | ∀ x y, x ≤ y → (r x = r y ∨ (r x ∈ A ∧ r y = r x+1)) →
    f x = true → f y = true}

def RankFits (r : BitString n → ℕ) (S : Pool n) :=
  ∀ x y, x ≤ y → r x = r y → precedes S x y

variable {r : BitString n → ℕ}

theorem partition_inputs (r : BitString n → ℕ) (A : Set ℕ) :
    inputs n ⊆ partitionPool r A := by
  rintro _ ⟨i,rfl⟩ x y h _
  exact Bool.le_iff_imp.mp (h i)

theorem partition_cut (r : BitString n → ℕ) (hi : i ∉ A) :
    (fun x => decide (r x ≤ i)) ∈ partitionPool r A := by
  intro x y _ hh
  simp only [decide_eq_true_eq]
  rcases hh with he | ⟨ha,he⟩
  · exact fun h => he ▸ h
  have hu : r x ≠ i := by rintro hx; exact hi (hx ▸ ha)
  omega

theorem partition_precedes (h : precedes (partitionPool r A) x y)
    (hx : r x ≤ i) (hy : i < r y) : i ∈ A := by
  by_contra hi
  have hu := h _ (partition_cut r hi) (decide_eq_true hx)
  exact hy.not_ge (of_decide_eq_true hu)

theorem partition_order (hm : Monotone r) (ha : ∀ i ∈ A, i%2 = 0)
    (h : precedes (partitionPool r A) x y) :
    x ≤ y ∧ (r x = r y ∨ (r x ∈ A ∧ r y = r x+1)) := by
  have hx := h.le (partition_inputs _ _)
  refine ⟨hx,?_⟩
  have hu := hm hx
  by_cases he : r x = r y
  · exact Or.inl he
  have hp := partition_precedes h le_rfl (show r x < r y by omega)
  have hl : r y ≤ r x+1 := by
    by_contra! hq
    have hv := ha _ (partition_precedes h (Nat.le_succ _) hq)
    have hh := ha _ hp
    omega
  exact Or.inr ⟨hp,by omega⟩

def squeezed (A : Finset ℕ) (j : ℕ) := (range j \ A).card

theorem squeezed_mono (A : Finset ℕ) : Monotone (squeezed A) := by
  intro j k h
  exact card_le_card (sdiff_subset_sdiff (range_mono h) (by rfl))

theorem squeezed_eq {A : Finset ℕ} {j k : ℕ} (hj : j ≤ i) (hk : i < k)
    (he : squeezed A j = squeezed A k) : i ∈ A := by
  have hu := eq_of_subset_of_card_le
    (sdiff_subset_sdiff (range_mono (hj.trans hk.le)) (show A ⊆ A by rfl)) he.ge
  by_contra hi
  have hh : i ∈ range k \ A := mem_sdiff.mpr ⟨mem_range.mpr hk,hi⟩
  rw [← hu] at hh
  exact hj.not_gt (mem_range.mp (mem_sdiff.mp hh).1)

theorem squeezed_rank {h : ℕ} (hm : Monotone r) (hr : ∀ x, r x ≤ h)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i%2 = 0) (hh : A ⊆ range h) :
    RankFits (squeezed A ∘ r) (partitionPool r (A : Set ℕ)) ∧
    ∀ x, squeezed A (r x) ≤ h - A.card := by
  constructor
  · intro x y hxy he f hf
    have hu := hm hxy
    apply hf x y hxy
    by_cases hz : r x = r y
    · exact Or.inl hz
    change squeezed A (r x) = squeezed A (r y) at he
    have hp := squeezed_eq le_rfl (show r x < r y by omega) he
    have hl : r y ≤ r x+1 := by
      by_contra! hq
      have hv := ha _ (squeezed_eq (Nat.le_succ _) hq he)
      have hb := ha _ hp
      omega
    exact Or.inr ⟨hp,by omega⟩
  intro x
  apply (squeezed_mono A (hr x)).trans
  rw [squeezed,card_sdiff_of_subset hh,card_range]

theorem prepare_holes {h : ℕ} (hm : Monotone r) (hr : ∀ x, r x ≤ h)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i%2 = 0) (hh : A ⊆ range h) (ht : A.card = excess h) :
    ∃ c ≤ level h, Run (inversionRules n) {∅} {partitionPool r (A : Set ℕ)} c := by
  obtain ⟨hfit,hle⟩ := squeezed_rank hm hr A ha hh
  apply rank_prepare (squeezed A ∘ r) ((squeezed_mono _).comp hm) hfit
  intro x
  apply (hle x).trans_lt
  rw [ht,excess]
  have hp := Nat.two_pow_pos (level h)
  omega

theorem finish_empty (hm : Monotone r) (ht : RankFits r S) :
    Run (inversionRules n) {partitionPool r ∅} {S} 0 := by
  apply monotone_run
  intro x y h
  obtain ⟨hx,he⟩ := partition_order hm (by simp) h
  exact ht _ _ hx (by simpa using he)

theorem finish_holes (hm : Monotone r) (ht : RankFits r S)
    (ha : ∀ i ∈ A, i%2 = 0) :
    ∃ c ≤ 1, Run (inversionRules n) {partitionPool r A} {S} c := by
  apply rank_run (fun x => r x%2)
  · intro x y h
    rcases (partition_order hm ha h).2 with he | ⟨hi,he⟩
    · omega
    have hh := ha _ hi
    omega
  · intro x y h he
    obtain ⟨hx,hu⟩ := partition_order hm ha h
    apply ht _ _ hx
    rcases hu with hh | ⟨_,hh⟩ <;> omega
  intro x
  rw [pow_one]
  omega

theorem exchange_holes (hm : Monotone r) (ha : ∀ i ∈ A, i%2 = 0) :
    Run (inversionRules n) ({partitionPool r A} + {partitionPool r B})
      ({partitionPool r (A ∩ B)} + {partitionPool r (A ∪ B)}) 0 := by
  have h₁ : Run (inversionRules n) {partitionPool r A ∪ partitionPool r B}
      {partitionPool r (A ∩ B)} 0 := by
    apply monotone_run
    intro x y h f hf
    obtain ⟨hu,hv⟩ := prec_union.mp h
    obtain ⟨hx,he⟩ := partition_order hm ha hu
    apply hf x y hx
    rcases he with hh | ⟨hi,hh⟩
    · exact Or.inl hh
    exact Or.inr ⟨⟨hi,partition_precedes hv le_rfl (by omega)⟩,hh⟩
  have h₂ : partitionPool r (A ∪ B) ⊆ partitionPool r A ∩ partitionPool r B := by
    intro f hf
    constructor
    · intro x y h he
      exact hf x y h (he.imp_right fun hh => ⟨Or.inl hh.1,hh.2⟩)
    intro x y h he
    exact hf x y h (he.imp_right fun hh => ⟨Or.inr hh.1,hh.2⟩)
  exact (weighted_exchange_run notCost _ _).trans (h₁.add (weighted_discard_run _ h₂))

end QGCT.Gap.Slices
