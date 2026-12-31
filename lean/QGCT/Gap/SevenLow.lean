module

public import QGCT.Gap.TriplePool

/-!
# A seven-bit witness for a two-copy saving

Each working pool prepares three negative literals, sharing two
of them. Their union supplies the target for free. The common
literals make a self-dual control function free in the intersection,
and one NOT on that control finishes the last output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Seven

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

abbrev Input := BitString 7
abbrev left := triple (n := 7) 0 2 4
abbrev right := triple (n := 7) 6 2 4

def control (x : Input) :=
  if x 2 then (if x 4 then x 0 && x 6 else x 3)
  else (if x 4 then x 3 else x 0 || x 6)

def low (x : Input) :=
  if x 2 then (if x 4 then !(control x) && x 1 && x 5 else x 3)
  else (if x 4 then x 3 else !(control x) || x 1 || x 5)

variable {x y : Input}

theorem control_dual : SelfDual control := by
  intro x
  cases h₂ : x 2 <;> cases h₄ : x 4 <;> simp [control,mirror,h₂,h₄]

theorem low_dual : SelfDual low := by
  intro x
  have hc := control_dual x
  cases h₂ : x 2 <;> cases h₄ : x 4 <;>
    simp only [low,hc,mirror,h₂,h₄] <;> simp

theorem triggers (h : precedes (left ∩ right) x y) :
    x ≤ y ∧ x 2 = y 2 ∧ x 4 = y 4 := by
  have hxy : x ≤ y := h.le (fun _ hf => ⟨Or.inl hf,Or.inl hf⟩)
  exact ⟨hxy,negative_equal h hxy (by simp [left,right,triple]),
    negative_equal h hxy (by simp [left,right,triple])⟩

theorem control_mono (h : precedes (left ∩ right) x y) : control x = true → control y = true := by
  obtain ⟨hh,h₂,h₄⟩ := triggers h
  have h₀ := Bool.le_iff_imp.mp (hh 0)
  have h₃ := Bool.le_iff_imp.mp (hh 3)
  have h₆ := Bool.le_iff_imp.mp (hh 6)
  cases e₂ : y 2 <;> cases e₄ : y 4 <;> simp [control,h₂,h₄,e₂,e₄] <;> tauto

theorem shared_dual : DualPool (left ∩ right) := (triple_dual _ _ _).subset Set.inter_subset_left

theorem control_free : control ∈ hull 2 (left ∩ right) :=
  (dual_hull shared_dual).mpr ⟨control_dual,fun _ _ h => control_mono h⟩

theorem low_mono (h : x ≤ y) (h₂ : x 2 = y 2) (h₄ : x 4 = y 4)
    (hc : x 2 = x 4 → !(control x) = true → !(control y) = true) :
    low x = true → low y = true := by
  have h₁ := Bool.le_iff_imp.mp (h 1)
  have h₃ := Bool.le_iff_imp.mp (h 3)
  have h₅ := Bool.le_iff_imp.mp (h 5)
  cases e₂ : y 2 <;> cases e₄ : y 4 <;>
    simp [low,h₂,h₄,e₂,e₄] at hc ⊢ <;> tauto

theorem joined : Run (invariantRules 7 2) {left ∪ right} {{low}} 0 := by
  apply hull_run
  apply Set.singleton_subset_iff.mpr
  have hd : DualPool (left ∪ right) :=
    fun g hg => hg.elim (triple_dual _ _ _ g) (triple_dual _ _ _ g)
  apply (dual_hull hd).mpr
  refine ⟨low_dual,?_⟩
  intro x y h
  obtain ⟨hxy,h₀,h₂,h₄⟩ := triple_precedes (h.restrict Set.subset_union_left)
  have h₆ := (triple_precedes (h.restrict Set.subset_union_right)).2.1
  apply low_mono hxy h₂ h₄
  intro he
  have hh : y 2 = y 4 := h₂.symm.trans (he.trans h₄)
  cases hy : y 4 <;> simp [control,h₀,h₂,h₄,h₆,hh,hy]

theorem finish : Run (invariantRules 7 2) {left ∩ right} {{low}} 1 := by
  let S := insert control (left ∩ right)
  let T := insert (fun x => !(control x)) S
  have hs : DualPool S := by
    rintro _ (rfl | h)
    · exact control_dual
    exact shared_dual _ h
  have ht : DualPool T := by
    rintro _ (rfl | h)
    · exact control_dual.neg
    exact hs _ h
  have hh : {low} ⊆ hull 2 T := by
    apply Set.singleton_subset_iff.mpr
    apply (dual_hull ht).mpr
    refine ⟨low_dual,?_⟩
    intro x y h
    obtain ⟨hxy,h₂,h₄⟩ := triggers (h.restrict (fun _ hg => .inr (.inr hg)))
    exact low_mono hxy h₂ h₄ (fun _ => h _ (Set.mem_insert _ _))
  have hg : Run (invariantRules 7 2) {S} {T} 1 :=
    visible_run 2 (gate_run S .not (fun _ => control) (fun _ => Set.mem_insert _ _))
  exact ((hidden_run control_free).trans hg).trans (hull_run hh)

theorem low_upper : invariantCost 2 {low} 2 ≤ 5 := by
  have h₁ : profileCost 2 left ≤ 2 := triple_cost _ _ _
  have h₂ : profileCost 2 right ≤ 2 := triple_cost _ _ _
  have hr := ((starting_run 2 left).add (starting_run 2 right)).trans
    (visible_run 2 (exchange_run _ _))
  have hh := hr.trans (joined.add finish)
  apply le_trans _ (by omega : profileCost 2 left + profileCost 2 right + 0 + (0+1) ≤ 5)
  apply cost_le
  rw [two_nsmul,two_nsmul]
  exact hh

end QGCT.Gap.Slices.Seven
