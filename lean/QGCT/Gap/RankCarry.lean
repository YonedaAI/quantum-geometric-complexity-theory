module

public import QGCT.Gap.RankCuts

/-!
# Concentrating missing boundaries in one pool

Each prepared pool omits t of the B even boundaries. Choose the
fresh omissions disjoint from the pending ones whenever possible.
Otherwise cover all B positions and repair that full set with one
negation. The number of missing boundaries is conserved by exchange.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h : ℕ} {r : BitString n → ℕ} {S : Pool n}
  {A E : Finset ℕ}

def evenCuts (h : ℕ) := (range (slots h)).image fun i => 2*i

theorem even_card (h : ℕ) : (evenCuts h).card = slots h := by
  rw [evenCuts,card_image_of_injective _ (by intro i j he; change 2*i = 2*j at he; omega),card_range]

theorem even_mem (ha : A ⊆ evenCuts h) (i : ℕ) (hi : i ∈ (A : Set ℕ)) : i%2 = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (ha hi)
  omega

theorem even_valid (ha : A ⊆ evenCuts h) (ht : A.card = excess h) :
    A ⊆ range h := by
  intro i hi
  have hp : 0 < excess h := ht ▸ card_pos.mpr ⟨i,hi⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (ha hi)
  exact mem_range.mpr (slots_mem (mem_range.mp hj) hp)

theorem fresh_mask {t : ℕ} (ha : A ⊆ E) (ht : t ≤ E.card) :
    ∃ F ⊆ E, F.card = t ∧ (A ∩ F = ∅ ∨ A ∪ F = E) := by
  rcases le_total t (E \ A).card with h | h
  · obtain ⟨F,hf,hc⟩ := exists_subset_card_eq h
    refine ⟨F,hf.trans sdiff_subset,hc,Or.inl ?_⟩
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (mem_sdiff.mp (hf (mem_inter.mp hi).2)).2 (mem_inter.mp hi).1
  obtain ⟨F,hu,hf,hc⟩ := exists_subsuperset_card_eq sdiff_subset h ht
  refine ⟨F,hf,hc,Or.inr (Subset.antisymm (union_subset ha hf) ?_)⟩
  intro i hi
  by_cases hh : i ∈ A
  · exact mem_union_left _ hh
  exact mem_union_right _ (hu (mem_sdiff.mpr ⟨hi,hh⟩))

def carry (r : BitString n → ℕ) (A : Finset ℕ) := partitionPool r (A : Set ℕ)

theorem prepare_carry (hm : Monotone r) (hr : ∀ x, r x ≤ h)
    (ha : A ⊆ evenCuts h) (ht : A.card = excess h) :
    ∃ c ≤ level h, Run (inversionRules n) {∅} {carry r A} c :=
  prepare_holes hm hr A (even_mem ha) (even_valid ha ht) ht

theorem carry_step (hm : Monotone r) (hr : ∀ x, r x ≤ h) (ht : RankFits r S)
    (ha : A ⊆ evenCuts h) :
    ∃ U ⊆ evenCuts h, ∃ q c : ℕ,
      q * slots h + U.card = A.card + excess h ∧ c ≤ level h + q ∧
      Run (inversionRules n) ({carry r A} + {∅}) ({S} + {carry r U}) c := by
  obtain ⟨F,hf,hc,hu⟩ := fresh_mask ha (t := excess h) (by rw [even_card]; exact excess_slots h)
  obtain ⟨d,hd,he⟩ := prepare_carry hm hr hf hc
  have hx : Run (inversionRules n) ({carry r A} + {carry r F})
      ({carry r (A ∩ F)} + {carry r (A ∪ F)}) 0 := by
    simp only [carry,coe_inter,coe_union]
    exact exchange_holes hm (even_mem ha)
  have hb := (he.left {carry r A}).trans hx
  have hh := card_union_add_card_inter A F
  rw [hc] at hh
  rcases hu with hi | hi
  · rw [hi,card_empty,add_zero] at hh
    rw [hi] at hb
    have hw : Run (inversionRules n) {carry r ∅} {S} 0 := by
      simpa only [carry,coe_empty] using finish_empty hm ht
    exact ⟨A ∪ F,union_subset ha hf,0,_,by simpa using hh,by omega,
      hb.trans (hw.right {carry r (A ∪ F)})⟩
  rw [hi,even_card] at hh
  rw [hi] at hb
  obtain ⟨e,he,hw⟩ := finish_holes hm ht (even_mem (show evenCuts h ⊆ evenCuts h by rfl))
  have hz : Run (inversionRules n) ({carry r (A ∩ F)} + {carry r (evenCuts h)})
      ({S} + {carry r (A ∩ F)}) e := by
    rw [add_comm]
    exact hw.right _
  exact ⟨A ∩ F,inter_subset_left.trans ha,1,_,by simpa using hh,by omega,hb.trans hz⟩

theorem carry_many (hm : Monotone r) (hr : ∀ x, r x ≤ h) (ht : RankFits r S) (N : ℕ) :
    ∃ A ⊆ evenCuts h, ∃ q c : ℕ,
      q * slots h + A.card = (N+1) * excess h ∧ c ≤ (N+1) * level h + q ∧
      Run (inversionRules n) ((N+1) • {∅}) (N • {S} + {carry r A}) c := by
  induction N with
  | zero =>
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (s := evenCuts h) (n := excess h)
      (by rw [even_card]; exact excess_slots h)
    obtain ⟨c,hu,he⟩ := prepare_carry hm hr ha hc
    exact ⟨A,ha,0,c,by simp [hc],by simpa,by simpa using he⟩
  | succ N ih =>
    obtain ⟨A,ha,q,c,hq,hc,h₀⟩ := ih
    obtain ⟨U,hu,t,e,hh,he,h₁⟩ := carry_step hm hr ht ha
    refine ⟨U,hu,q+t,c+e,?_,?_,?_⟩
    · rw [Nat.add_mul,Nat.succ_mul (N+1)]
      omega
    · rw [Nat.succ_mul (N+1)]
      omega
    rw [succ_nsmul,succ_nsmul ({S} : Multiset (Pool n)),add_assoc]
    have h₂ := h₀.right {∅}
    rw [add_assoc] at h₂
    exact h₂.trans (h₁.left _)

end QGCT.Gap.Slices
