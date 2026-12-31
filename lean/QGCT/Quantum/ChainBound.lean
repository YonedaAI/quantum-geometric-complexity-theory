module

public import QGCT.Quantum.ChainCapacity

/-!
# A size bound when most inputs begin with two single-reader wires

Every early second gate except the last must feed at least eight
first gates, at least two early second gates, or a gate outside both
sets. Counting their argument capacities gives a coefficient over two
for sufficiently many such inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Chains

variable {n t : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  (R : Chains C E)

def charge (t : ℕ) (i : ↥E) : ℕ :=
  2 * (R.fans R.toReaders.marked i).card +
    8 * (R.fans (R.level t) i).card + 16 * (R.fans (R.outside t) i).card

lemma charge_lower (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E 7 t) (he : 1 < E.card)
    (i : ↥E) {l : ↥E} (hl : l ∈ R.early t) (hil : R.second i < R.second l) :
    16 ≤ R.charge t i := by
  by_contra! hsmall
  unfold charge at hsmall
  have h₁ : (R.fans R.toReaders.marked i).card ≤ 7 := by omega
  have h₂ : (R.fans (R.level t) i).card ≤ 1 := by omega
  have h₃ : (R.fans (R.outside t) i).card = 0 := by omega
  let S := univ.filter fun j => R.first j ∈ R.fans R.toReaders.marked i
  have hS : S.card ≤ 7 := by
    apply le_trans _ h₁
    exact card_le_card_of_injOn R.first (fun _ hj => (mem_filter.mp hj).2)
      (R.toReaders.marker_injective hc hf he).injOn
  obtain ⟨j,hj,hij,honly⟩ : ∃ j ∈ R.early t, R.second i < R.second j ∧
      ∀ g ∈ R.fans (R.level t) i, g = R.second j := by
    by_cases hpos : (R.fans (R.level t) i).Nonempty
    swap
    · exact ⟨l,hl,hil,fun _ h => (hpos ⟨_,h⟩).elim⟩
    obtain ⟨g,hg⟩ := card_eq_one.mp (Nat.le_antisymm h₂ (card_pos.mpr hpos))
    have hmem := mem_filter.mp (show g ∈ R.fans (R.level t) i by rw [hg]; simp)
    obtain ⟨j,hj,heq⟩ := mem_image.mp hmem.1
    obtain ⟨p,hp,hp'⟩ := slot_of_mem hmem.2
    have hlt := C.program.lt_of_lines_wires_eq_gate p.1 p.2 _ hp'
    rw [hp,← heq] at hlt
    refine ⟨j,hj,hlt,fun g' h' => ?_⟩
    rw [heq]
    exact mem_singleton.mp (hg ▸ h')
  have hne : i ≠ j := fun h => hij.ne (congrArg R.second h)
  apply R.no_early_merge hn hc hf ht hne hj S hS
  refine ⟨hij.le, fun _ p hp => ?_⟩
  have harg : Wire.gate (R.second i) ∈ args C p.1 := hp ▸ slot_in p
  by_cases hg : p.1 ∈ R.toReaders.marked
  · obtain ⟨j,_,hj'⟩ := mem_image.mp hg
    exact Or.inr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨R.toReaders.marker_mem _,by rw [show R.first j = p.1 from hj']; exact harg⟩⟩,hj'.symm⟩
  by_cases hg' : p.1 ∈ R.level t
  · exact Or.inl (honly _ (mem_filter.mpr ⟨hg',harg⟩))
  have ho : p.1 ∈ R.outside t := mem_compl.mpr (notMem_union.mpr ⟨hg,hg'⟩)
  have hmem : p.1 ∈ R.fans (R.outside t) i := mem_filter.mpr ⟨ho,harg⟩
  rw [card_eq_zero.mp h₃] at hmem
  exact (notMem_empty _ hmem).elim

theorem total_charge (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E 7 t) (he : 1 < E.card) :
    16 * (R.early t).card ≤ (∑ i ∈ R.early t, R.charge t i) + 16 := by
  by_cases h : (R.early t).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨l,hl,hmax⟩ := exists_max_image _ R.second h
  have hsum : (∑ _ ∈ (R.early t).erase l, 16) ≤ ∑ i ∈ R.early t, R.charge t i := by
    apply le_trans _ (sum_le_sum_of_subset (erase_subset l (R.early t)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hne' : R.second i ≠ R.second l :=
      fun h' => hne (R.second_injective hn hc hf ht hi hl h')
    exact R.charge_lower hn hc hf ht he i hl (lt_of_le_of_ne (hmax i hi) hne')
  rw [sum_const, smul_eq_mul, card_erase_of_mem hl] at hsum
  omega

theorem size_bound (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E 7 t) (he : 1 < E.card) (R : Chains C E) :
    70 * E.card ≤ 32 * C.size + 40 * t + 96 := by
  have h := R.total_charge hn hc hf ht he
  simp only [charge, sum_add_distrib, ← mul_sum] at h
  have h₁ := R.fan_sum hn hc hf ht _ 1 R.first_cap
  have h₂ := R.fan_sum hn hc hf ht (R.level t) 1 (R.second_cap hn hc hf)
  have h₃ := R.fan_sum hn hc hf ht (R.outside t) 2 (fun _ _ => Or.inl le_rfl)
  have hmark := R.toReaders.card_marked hc hf he
  have hearly := R.early_card hc hf he t
  have hlevel : (R.level t).card = (R.early t).card :=
    card_image_of_injOn (R.second_injective hn hc hf ht)
  have hsum : R.toReaders.marked.card + (R.level t).card + (R.outside t).card = C.size := by
    rw [← card_union_of_disjoint (R.disjoint_levels hn hc hf t), outside, card_add_card_compl,
      Fintype.card_fin]
  omega

end QGCT.Quantum.Components.Chains
